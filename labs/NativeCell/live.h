#pragma once
#include <lean/lean.h>
#include <lean/mimalloc.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>

#define CHECK(x) do { if (!(x)) { fprintf(stderr, "failed: %s\n", #x); exit(1); } } while (0)

struct block { uintptr_t address; unsigned hits; };
static bool visit(const mi_heap_t *heap, const mi_heap_area_t *area,
                  void *ptr, size_t size, void *arg) {
    struct block *b = arg;
    if ((uintptr_t)ptr == b->address) b->hits++;
    return true;
}

// Only compare integer addresses after release. Never read a retired header.
static unsigned live(uintptr_t address) {
    struct block b = {address, 0};
    CHECK(mi_theap_visit_blocks(mi_theap_get_default(), true, visit, &b));
    return b.hits;
}
