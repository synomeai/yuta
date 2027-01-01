#include <assert.h>
#include <stdio.h>
#include <stdlib.h>
#include "generated.h"

static const char *show(Box b) { assert(b.bit <= 1); return b.bit ? "Box(On)" : "Box(Off)"; }
typedef struct { const Box *x, *y; } View;
static unsigned inspect(View v) { return v.x->bit + v.y->bit; }

int main(void) {
    for (unsigned i = 0; i < 2; ++i) {
        Box x = {i};
        Pair p = observe(&x);
        printf("(%s, %s)\n", show(p.result), show(p.old));
        printf("%s\n", show(fresh(i)));
        assert(x.bit == i);
    }
    // A scoped closure-like view, two aliases, one read result escapes.
    // Logical high-water marks in slots, not RSS or allocator timings.
    const size_t n = 100000;
    Box *arena = malloc(n * sizeof *arena);
    if (!arena) return 1;
    for (int reset = 0; reset <= 1; ++reset) {
        size_t top = 0, peak = 0, sum = 0;
        for (size_t i = 0; i < n; ++i) {
            size_t mark = top;
            assert(top < n);
            Box *x = &arena[top++];
            x->bit = i & 1;
            if (top > peak) peak = top;
            unsigned r = inspect((View){x,x});
            x->bit = 1 - x->bit;
            sum += r + x->bit;
            if (reset) top = mark;
        }
        assert(peak == (reset ? 1 : n) && sum == 3*n/2);
        fprintf(stderr, "reset=%d peak=%zu slots checksum=%zu\n",reset,peak,sum);
    }
    free(arena);
}
