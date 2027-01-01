#include "live.h"

extern lean_object *probe_make(lean_object *, lean_object *);
extern lean_object *probe_share(lean_object *);
extern lean_object *probe_read(lean_object *);
extern void lean_initialize_runtime_module(void);

static unsigned count(lean_object *c, unsigned g, unsigned v) {
    CHECK(live((uintptr_t)c) == 1 && lean_ctor_num_objs(c) == 2);
    CHECK(lean_ctor_get(c, 0) == lean_box(g));
    lean_object *payload = lean_ctor_get(c, 1);
    CHECK(live((uintptr_t)payload) == 1 && lean_obj_tag(payload) == 1);
    CHECK(lean_ctor_get(payload, 0) == lean_box(v));
    CHECK(lean_internal_get_rc(c) > 0);
    return lean_internal_get_rc(c);
}

int main(void) {
    lean_initialize_runtime_module();
    unsigned g = 0, v = 37;
    lean_object *c = probe_make(lean_box(g), lean_box(v));
    uintptr_t p = (uintptr_t)c;
    unsigned a = count(c, g, v);
    uintptr_t payload = (uintptr_t)lean_ctor_get(c, 1);
    lean_object *pair = probe_share(c);
    CHECK(lean_is_exclusive(pair) && lean_ctor_get(pair, 0) == c && lean_ctor_get(pair, 1) == c);
    // Move both fields out before freeing just the pair shell.
    lean_object *left = lean_ctor_get(pair, 0), *right = lean_ctor_get(pair, 1);
    uintptr_t shell = (uintptr_t)pair;
    lean_free_object(pair);
    CHECK(!live(shell));
    unsigned b = count(right, g, v);
    CHECK(probe_read(left) == lean_box(v));
    unsigned d = count(right, g, v);
    CHECK(probe_read(right) == lean_box(v));
    CHECK(!live(p) && !live(payload));
    printf("%" PRIuPTR " %u %u %u %u %u\n", p, g, v, a, b, d);
}
