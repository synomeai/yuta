#include <stdio.h>
#include <stdlib.h>
#include <assert.h>

typedef struct Node Node;
struct Node { unsigned family, tag, n; Node *field[WIDTH]; };
typedef struct Page Page;
struct Page { Page *prev; size_t used; Node cells[32]; };
typedef struct { Page *page; size_t count; } Arena;
static size_t live, peak, allocated, overwritten, released;
static Node *take(Arena *a) {
    if (!a->page || a->page->used == 32) {
        Page *p = malloc(sizeof *p);
        if (!p) abort();
        p->prev = a->page;
        p->used = 0;
        a->page = p;
    }
    ++allocated; ++a->count;
    if (++live > peak) peak = live;
    return &a->page->cells[a->page->used++];
}
static Node *build(Arena *a, Node *dst, Node value) {
    if (dst) ++overwritten;
    else dst = take(a);
    *dst = value;
    return dst;
}
static void reset(Arena *a) {
    live -= a->count;
    while (a->page) {
        Page *p = a->page;
        a->page = p->prev;
        free(p);
    }
    a->count = 0;
}
// The harness only receives well-typed values from the checked input adapter.
static Node *input(Arena *a) {
    unsigned family, tag, n;
    if (scanf("%u",&family)!=1) abort();
    if (!family) return NULL;
    if (scanf("%u%u",&tag,&n)!=2 || n>WIDTH) abort();
    Node *x = take(a);
    *x = (Node){family,tag,n,{NULL}};
    for (unsigned i=0;i<n;i++) x->field[i]=input(a);
    return x;
}
static void show(Node *x) {
    if (!x) { printf("0 "); return; }
    printf("%u %u %u ",x->family,x->tag,x->n);
    for (unsigned i=0;i<x->n;i++) show(x->field[i]);
}
