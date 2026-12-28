# 欄の型を隠した数の交換
**反例あり。** `grown` と `docs/one-search.md` は維持し、`Tests/search.py` の `box` と `named` は拒否を確認するようにした。
同じファイルの `offered_cases` に、次の出力差と、新版だけに N を足して `S@2.0` で分ける成功例も入れた。

```yuta
Spec S { data Bit { Off = 0; On = 1; } data T; data N { 0(Bit,T); } fn a:T; fn f:N { S.0(On,a) } }
Impl I : S { data T { A = 0; B = 1; } fn a { B } }
```
これを old.yuta、T の末尾だけに `C = 2; D = 3;` を足したものを new.yuta とする。
`.lake/build/bin/yuta run old.yuta -- f` は 3、new.yuta では 5。N の並びも名前も数の付け方も同じだが、印字は `1 × T の値の個数 + 1` になる。
`.lake/build/bin/yuta exchange old.yuta -- new.yuta` は N で拒否する。
一時コピーで外側の宣言が同じときだけ制限を外すと、全組を関係付け、常に新版の B に移すことで `movedT` と `a_same` が穴なく通った。そこでの `f` と `f@2` も 3 と 5。
入力の省略記法 `3` は T が非公開で両版とも拒否（入れ子、再帰欄でも同じ）。差が出たのは公開された N の出力。

`lake build Yuta yuta Tests` 成功。次の6項目は直列で全件成功（字句5,024件、往復2万本と99ファイル）。
`python3 Tests/run.py Tests/search.py Tests/conflict.py Tests/one_limits.py Tests/one.py round-trip Tests/OneLexer.lean`
全24項目の一括実行はせず、次の18項目は未実施。
one-parser、codegen、source-meaning（holes あり・なし）、one-link、OneReread、qualified、outside、long、
tools、spec_parts、pieces、SourceGaps、OneGenerate、lex_search、diagnostics、ecosystem、layers。
