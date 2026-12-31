#include "live.h"

typedef lean_object Obj;
static Obj *cons(Obj *x, Obj *xs) {
    Obj *r = lean_alloc_ctor(1, 2, 0);
    lean_ctor_set(r, 0, x);
    lean_ctor_set(r, 1, xs);
    return r;
}

// Only immediate Nat indices are supported. The returned list does not
// retain any heap references from the result under measurement.
static Obj *edge(Obj *opt, Obj *tail, size_t n) {
    if (lean_is_scalar(opt)) {
        CHECK(opt == lean_box(0));
        return tail;
    }
    CHECK(lean_obj_tag(opt) == 1 && lean_ctor_num_objs(opt) == 1);
    Obj *i = lean_ctor_get(opt, 0);
    CHECK(lean_is_scalar(i) && lean_unbox(i) < n);
    return cons(i, tail);
}

static Obj *children(Obj *box, size_t n) {
    unsigned tag = lean_obj_tag(box);
    CHECK(tag <= 2 && lean_ctor_num_objs(box) == (tag == 0 ? 3 : 2));
    Obj *out = lean_box(0);
    if (tag == 1)
        return edge(lean_ctor_get(box, 0), edge(lean_ctor_get(box, 1), out, n), n);
    Obj *xs = lean_ctor_get(box, tag == 0 ? 2 : 0);
    while (!lean_is_scalar(xs)) {
        CHECK(lean_ctor_num_objs(xs) == 2);
        out = edge(lean_ctor_get(xs, 0), out, n);
        xs = lean_ctor_get(xs, 1);
    }
    Obj *ordered = lean_box(0);
    while (!lean_is_scalar(out)) {
        Obj *next = lean_ctor_get(out, 1);
        lean_ctor_set(out, 1, ordered);
        ordered = out;
        out = next;
    }
    return ordered;
}

// Only the test binary redirects Driver.save and the final shrink.
// Keep numeric addresses, never a reference that could change uniqueness.
static _Thread_local uintptr_t *sites;
static _Thread_local size_t peak;
static _Thread_local int shrunk;
static _Thread_local size_t remaining;

// The last constructor operation in JointClosure must produce the
// exact object handed to Driver.save. A retag reuses an exclusive shell.
static _Thread_local uintptr_t produced;
static _Thread_local size_t reused;
static _Thread_local int retagged;

Obj *native_ctor(unsigned tag, unsigned fields, unsigned bytes) {
    Obj *box = lean_alloc_ctor(tag, fields, bytes);
    produced = (uintptr_t)box;
    retagged = 0;
    return box;
}

void native_retag(Obj *box, uint8_t tag) {
    CHECK(lean_is_exclusive(box));
    lean_ctor_set_tag(box, tag);
    produced = (uintptr_t)box;
    retagged = 1;
}

Obj *native_push(Obj *h, Obj *box) {
    CHECK(produced == (uintptr_t)box);
    produced = 0;
    reused += retagged;
    CHECK(!shrunk && lean_array_size(h) == peak);
    CHECK(!lean_is_scalar(box) && live((uintptr_t)box) == 1 && lean_is_exclusive(box));
    sites = realloc(sites, (peak + 1) * sizeof(*sites));
    CHECK(sites);
    sites[peak++] = (uintptr_t)box;
    Obj *out = lean_array_push(h, box);
    CHECK(lean_array_size(out) == peak && lean_array_uget_borrowed(out, peak-1) == box);
    return out;
}

static void resident(Obj *h, size_t n) {
    CHECK(lean_array_size(h) == n && lean_is_exclusive(h));
    for (size_t i = 0; i < n; ++i) {
        Obj *box = lean_array_uget_borrowed(h, i);
        CHECK((uintptr_t)box == sites[i] && live(sites[i]) == 1 && lean_is_exclusive(box));
    }
}

static Obj *observed_pop(Obj *h) {
    CHECK(remaining && lean_array_size(h) == remaining);
    Obj *out = lean_array_pop(h);
    CHECK(!live(sites[--remaining]));
    resident(out, remaining);
    return out;
}

#include "shrink.inc"

extern Obj *l_Array_shrink___redArg(Obj *, Obj *);
static Obj *trim(Obj *h, Obj *limit, int per_pop) {
    CHECK(!shrunk && lean_is_scalar(limit) && lean_unbox(limit) <= peak);
    size_t n = lean_unbox(limit);
    resident(h, peak);
    remaining = peak;
    Obj *out = per_pop ? observed_trim(h, limit) : l_Array_shrink___redArg(h, limit);
    CHECK(!per_pop || remaining == n);
    resident(out, n);
    for (size_t i = n; i < peak; ++i) CHECK(!live(sites[i]));
    printf("%s new=%zu retag=%zu pop=%zu\n", per_pop ? "step" : "bulk",
           peak-reused, reused, peak-n);
    shrunk = 1;
    return out;
}

Obj *native_shrink(Obj *h, Obj *limit) { return trim(h, limit, 1); }
Obj *native_bulk(Obj *h, Obj *limit) { return trim(h, limit, 0); }

Obj *native_observe(Obj *result) {
    CHECK(lean_is_exclusive(result));
    Obj *root = lean_ctor_get(result, 0), *h = lean_ctor_get(result, 1);
    CHECK(lean_is_exclusive(h));
    size_t n = lean_array_size(h);
    CHECK(n > 0 && !lean_is_scalar(root));
    Obj *index = lean_ctor_get(root, 0);
    CHECK(lean_is_scalar(index) && lean_unbox(index) == n - 1);
    uintptr_t array = (uintptr_t)h, shell = (uintptr_t)result;
    CHECK(live(array) == 1 && live(shell) == 1);
    CHECK(shrunk && n <= peak);
    resident(h, n);
    Obj *rows = lean_mk_empty_array();
    for (size_t i = 0; i < n; ++i) {
        Obj *box = lean_array_uget_borrowed(h, i);
        rows = lean_array_push(rows, children(box, n));
    }
    // Keep the array alive while dropping the outer result. All boxes
    // survive. An alias to the array does not increment any box count.
    lean_inc_ref(h);
    CHECK(lean_internal_get_rc(h) == 2);
    lean_dec_ref(result);
    CHECK(!live(shell) && live(array) == 1);
    resident(h, n);
    // Do not access any box through its logical indices after this call.
    lean_dec_ref(h);
    CHECK(!live(array));
    for (size_t i = 0; i < n; ++i) CHECK(!live(sites[i]));
    Obj *addresses = lean_box(0);
    for (size_t i = peak; i > 0; --i)
        addresses = cons(lean_usize_to_nat(sites[i-1]), addresses);
    free(sites);
    sites = NULL; peak = reused = 0; shrunk = 0;
    Obj *pair = lean_alloc_ctor(0, 2, 0);
    lean_ctor_set(pair, 0, addresses);
    lean_ctor_set(pair, 1, rows);
    return lean_io_result_mk_ok(pair);
}
