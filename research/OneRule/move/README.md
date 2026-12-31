# 取り消しのある1行の編集欄(2026-12-27、main 3c5dfda4)

このディレクトリでは `Spec.yuta` が仕様、`Flat.yuta` と `Zipper.yuta` が実装と証明、`Move.yuta` が交換とその証明、`Live.yuta` が使う側である。以下はここから実行する。

~~~sh
yuta Spec.yuta Flat.yuta
yuta exchange Spec.yuta Flat.yuta -- Spec.yuta Zipper.yuta -- Move.yuta Live.yuta
yuta exchange Spec.yuta Flat.yuta -- Spec.yuta Zipper.yuta -- Move.yuta Live.yuta -- undo1
~~~

`Flat` で A、B を入力し、B を消してから `Zipper` に移る。`undo1` は `View(Then(Then(Start, A), B), End)` を返す。[交換の条件](../../../docs/one-search.md#交換)は移行後に残った仕事にかかる。

## cases（元の実験の記録）

| ファイル | 見るもの |
|---|---|
| nested-index.yuta | `match h { Q(a, b, e) => match e { … }; }` で、`e` の添字 `add(a, b)` と枝の形の等式が使えない。3つの枝とも `type mismatch` |
| nested-index-helper.yuta | 同じ証明を、添字を変数にした補助の法則に分けると通る |
| binder-usage.yuta(Spec.yuta と一緒に) | `match w as e` が、理由も変数名もなく `binder usage` で止まる |
| Ops.yuta + unreachable-Flat.yuta | 法則のない仕様なら main の `exchange` は条件を出すが、全状態を移すことを求める。`run … -- odd` は、操作で作れない `Flat(End, 1, Nil)` が `Zipper` と違う画面を出すことを示す |
| without-looks.yuta | `compare ../Spec.yuta -- without-looks.yuta` は `undecided`。`looks` を破る実装があるので、答えは `stronger` のはず |
| fill-same-screen.yuta | `?same` は3行で書けるが `fill` は見つけない |
