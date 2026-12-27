# 点の後の数(`S.0`): 反例探しの依頼

枝: `fix/number-names`(/mnt/project-files/selfhost/number-names.bundle)。番号は bfc12f17、main 3636a847 の上の1コミット。

## 変更

- `Yuta/Surface/Parse.lean` の `lex`: 大文字で始まる語の点の後に、字だけでなく数字で始まる語も許す。数字で始まる語の形
  (数字だけ、先頭に余分な `0` を付けない)は、点の前でも後でも同じ `misspelt` が見る。
- `Yuta/Surface/Syntax.lean` の `isUpper`: 点の後の名前が数なら、構成子の名前とみなす。
- `Examples/Lexer/Spec.yuta`: 点の後は普通の語と同じ状態にする(状態 `Dotted` をなくした)。`Direct` と `Proof` は変えていない。

## 主張

1. 広がるだけ: 前の版が受理したプログラムは、今の版も受理し、意味(構文木、核の項、`run`、`compare`、`exchange` の答え)は同じ。
2. 名前と数: `M.n`(`n` は数字の列)は、`M` が宣言した名前 `n` の構成子だけを指す。`n` を短い書き方の数として読むことはない。
   点のない `n` の読み方は変わらない。
3. 位置: `M.n` を書けるのは、`M.C`(`C` は大文字で始まる構成子)を書ける所だけ。宣言の名前、束縛、`= m` の数、型の位置には書けない。
4. 書き出し: `Resolve.Place.word` が書く `M.n` は、字句として1語に読め、同じ宣言を指す(前の反例 `Spec S{data T;data N{0(T);}fn f:N;}` の
   `yuta exchange V -- V` が落ちない)。
5. 字句解析の一致: Lean の `Surface.lex` と yuta の `lex`(`Tests/OneLexer.lean` の読む側を通す)は、どの文字列でも同じ字句か、
   同じ場所と同じ文面の誤りになる。
6. 構文解析の一致: yuta の構文解析2つと Lean の `parse` は、`M.n` を含む列でも同じ木になるか、両方が断る。

## 特に見てほしい所

- `isNumeral` を見る所(Terms、Written、Parse、Syntax)に `M.0` が届いたとき。欄のある構成子 `0(T)` を欄なしで書いた `M.0`、
  欄の足りない `M.0` を関数として渡すとき、数を持つ型と持たない型の両方。
- 版の番号の付いた `S@2.0`、`second` と `original` を通した往復、`compare` の候補が2つある名前。
- `0` と `M.0` を混ぜた `match`、同じモジュールに `0` を持つ型が2つあるとき。

## 前からある別の拒否(この変更によらない)

`match S@2.Zero(I@2.X) { S@2.Zero(x) => x; S@2.One => I@2.X; }` を交換の `Impl` に書くと、検査は通るのに照合が
`Zero was not translated for these fields` と断る。main ea4ffc28 でも、60ca94aa でも、3636a847 でも同じ。型の分からない所で構成子を読み直すとき
(`Reread.build` の `want = none`)に起きる。間違いを通す例ではない。再現:

```
Spec S { data T; data N { Zero(T); One; } fn f: N; }
Impl I : S { data T { X; } fn f { Zero(X) } }
```
に `yuta exchange V -- V -- M` で
```
Impl M : Exchange { use I; use I@2; data SameT(a: T, b: T@2) { All(a: T, b: T@2): SameT(a, b); }
  fn moveT(s) { match S@2.Zero(I@2.X) { S@2.Zero(x) => x; S@2.One => I@2.X; } } }
Proof P : Exchange for M { law movedT(s) { All(s, I@2.X) } law f_same { Zero(I.X, I@2.X, All(I.X, I@2.X)) } }
```
