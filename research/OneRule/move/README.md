# 取り消しのある1行の編集欄(2026-12-27、main 3c5dfda4)

`Spec.yuta`(仕様)、`Zipper.yuta` と `Flat.yuta`(実装と証明)、`Client.yuta`(仕様だけを使う法則)。処理系は変えていない。

~~~sh
yuta Spec.yuta Flat.yuta
yuta run Spec.yuta Flat.yuta Client.yuta -- screen 'Press(Type(A), Press(Undo, Done))'
~~~

`move/` は `Flat` から `Zipper` への交換。main は断り、UK-H72 の試作(resume/one-rule/one-rule.bundle、c7bad3249)では `exchangeable`。

~~~sh
yuta exchange Spec.yuta Flat.yuta -- Spec.yuta Zipper.yuta -- move/Move.yuta move/Live.yuta -- undo1
~~~

## cases

| ファイル | 見るもの |
|---|---|
| nested-index.yuta | `match h { Q(a, b, e) => match e { … }; }` で、`e` の添字 `add(a, b)` と枝の形の等式が使えない。3つの枝とも `type mismatch` |
| nested-index-helper.yuta | 同じ証明を、添字を変数にした補助の法則に分けると通る |
| binder-usage.yuta(Spec.yuta と一緒に) | `match w as e` が、理由も変数名もなく `binder usage` で止まる |
| Ops.yuta + unreachable-Flat.yuta | 法則のない仕様なら main の `exchange` は条件を出すが、全状態を移すことを求める。`run … -- odd` は、操作で作れない `Flat(End, 1, Nil)` が `Zipper` と違う画面を出すことを示す |
| without-looks.yuta | `compare ../Spec.yuta -- without-looks.yuta` は `undecided`。`looks` を破る実装があるので、答えは `stronger` のはず |
| fill-same-screen.yuta | `?same` は3行で書けるが `fill` は見つけない |
