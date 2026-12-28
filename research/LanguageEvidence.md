# 編集欄で見つけた不足の直し(2026-12-27、main 3c5dfda4 の上)

| 枝 | 内容 | main に入れる条件 |
|---|---|---|
| fix/usage-reason | `binder usage` をなくし、理由を `Refusal` のまま残す | 合否は同じ。普通の取り込みでよい |
| fix/evidence-from-index | `compare` と `fill` の反例探しの直し | 答えが変わる。Codex の反例探しの後 |

2つは別々に main から出ている。前者は `World`、`Kernel`、`Terms` など、後者は `Sample.lean` だけを変える。

## fix/usage-reason

**原因。** 核は宣言を断るとき、はい、いいえしか答えない。`Env.reason` は後から理由を推測し、残りをすべて「使用回数の誤り」としていた。本体のない宣言(穴)には使うものがないので、この推測はいつも間違っている。本当の原因は、穴の文脈にある変数の型が合わないことだった。さらに `Reason` を文字列の `Refusal` に落とす暗黙の変換があり、何についての理由かが消えていた。

**直し。** 本体がなければ型を調べる。暗黙の変換を消し、`Reason` は必ず「何について」を付けて `Refusal`(`kernel`、`untyped`、`unfit`)に入れる。変換がないので、付け忘れは Lean の型の誤りになる。`yuta run` の入力と、部品をつなぐときの文面も同じ形になった。

~~~text
前: binder usage
今: the type of e does not hold together here: type mismatch: a part of this has another type than its place asks for
~~~

**残り。** `Refusal.said`(文だけの理由)は残る。`"recursion"`、`"group"`、`"pattern"` のような1語だけの内部の文が `Terms.lean` にあり、表に出る例は見つけていない。全部をデータにする変更はしていない。

## `match w as e` の余分な拒否(直していない)

[as-equation.yuta](scripts/language-evidence/as-equation.yuta) の `refused` は、`as e` を外すと通り、添字を変数にしても通る。`matched`(Terms.lean)は `w` を変数 `y` に一般化して `e : y == w` を文脈に足すが、`y` の `match` で添字を一般化しても、`e` の型の添字は元のままになる、と読んでいる(読んだだけで、直して確かめてはいない)。入れ子の `match` で添字の等式が失われる件(../line-editor/cases/nested-index.yuta)と、文脈を目標と一緒に一般化しない点が共通する。受理が広がるので Codex の後。

## fix/evidence-from-index

**原因。** 問いの作り方は正しい。`looks` のない仕様の実装も見つかっていた。しかし `looks(b, v, p, h: Stands(b, Model(v, p)))` が偽になる入力を見つけられなかった。`valuesIn` は構成子の深さ3までの値を並べ、証拠 `Stands(b, m)` の欄 `b`、`m` にも同じ上限をかける。証拠は中の値より1段深いので、値は並ぶのに、その値についての証拠だけが並ばない。

**直し。** 構成子 `C(x…): D(r…)` の値を型 `D(i…)` で並べるとき、`r` と `i` を先に照らし、決まる欄は添字から取る(`forced`)。数え上げるのは残りの欄だけ。上限の数は変えていない。添字に出ない欄だけの型では前と同じになる。

**答えの変化。** 仕様から法則を消すか1語変えた比較79組で、変わったのは2組、どちらも `undecided` から `stronger`。`fill` は40本で4本、どれも「わからない」から `needed`。消えた法則の数は見ていない。

## Codex に見てほしい主張(fix/evidence-from-index)

`d` は受理された環境、`a` は閉じた型とする。

1. **typed**: `v ∈ valuesIn d n a` なら `v : a`。心配な所は、前の欄に依存する型の欄を添字から取る場合。前の欄が数え上げで決まり、添字から取った値の型と合わないことはないか。最後に `r[x…]` と `i…` の全体を比べるので、合わない組は落ちると考えている。
2. **forced**: `forced r i known = none` なら、`r[xs] = i` となる `xs` はない。`some known'` なら、`r[xs] = i` となるどの `xs` も `known'` と一致する。`r` に関数の呼び出しがある所は何も言わない。
3. **more**: 前の版が並べた値は、数の上限(`few`、`4 * few`、`tries`)で切られない限り、今も並ぶ。
4. **answer**: `compare` が `fails` と答えたら、示した実装は1つ目の仕様を満たし、示した入力で法則は偽。1 が破れると、ここが間違う。

反例探しの候補: 同じ変数が `r` に2回出る構成子、消える欄と `index` の欄、互いに参照する型(`sort` の添字)、添字に関数の値がある型、等式の型。破れたときの安い守りは、見つけた入力に法則を当てはめた項を核に検査させること。
