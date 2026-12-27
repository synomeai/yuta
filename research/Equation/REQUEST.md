# 等式の `match`(`absurd` と `inject` をなくす)

ブランチ exp/equation-match 3a9f4473(exp/index-equations-2 821b0ce の上)。束は `../equation-match.bundle`。main には入れていない。

## 書き方

| 以前 | 今 |
|---|---|
| `absurd(e)` | `match e { }` |
| `rewrite inject(e); t`、`let (a, b) = inject(e); rewrite a; rewrite b; t` | `match e { refl => t; }` |
| `f(x, inject(e))` | `f(x, match e { refl => refl; })` |
| `let h = inject(e); t` | `let h: a == b = match e { refl => refl; }; t`(型を書く) |

`refl` はパターンになった。変数の名前には前と同じく使えない。`absurd` と `inject` は普通の名前になった。`rewrite` は残る(向きを選ぶとき)。

## 規則

等式の両辺を、添字の等式と同じ手続き(`constraints`)で解く。

1. 構成子が食い違えば、場合は0個。
2. 変数が決まれば、目標、仮定、項の中の変数を置き換える。
3. 解けずに残った等式は `rewrite` と同じに使う。相手を含む側があれば、それを相手で置き換える(`k == S(k)` なら `S(k)` を `k` に)。なければ呼び出しを、もう一方の辺で置き換える。どちらでもなければ左を右で置き換える。

3 が必要だった。2 までだと、`law endless(x: N, e: x == S(x)): Never` の帰納の段で `S(k) == S(S(k))` から `k == S(k)` を取り出せない。`inject` では書けて `match` では書けない例は、これが唯一見つかったもので、3 で書けるようになった。

照合(`Reread`)は、等式の値を1つの構成子を持つ値として開く。`absurd`、`inject` の特別扱い、`readable` をなくした。空の `match` は、起こる場合が1つでもあれば断る(README.md の 5 の直しを含む)。`learn` は、新しい事実をそれまでの事実にも使い、相手を含む側を置き換える。

## 項は同じか

`terms.py` と `pairs.txt` で、両方の書き方を同じ処理系に通して、正規形にした核の項を比べた。

- `absurd(e)` と `match e { }`: 5例とも同じ項。場合が0個の `elim` にはならない。`Compile.impossible` はそのままでよく、1行を消すこともできない。
- `rewrite` を使う書き方: 同じ向きに置き換えたときは同じ項(比べた3例)。向きが逆のとき、待っている呼び出しに名前が付くとき、欄が複数あるときは違う項になる。
- 証明としての `inject(e)` と `match e { refl => refl; }`: 違う項。後者は、取り出した等式に沿って `refl` を運ぶ。

違いは等式の証明の中だけで、実行の結果には出ない。証明の項を文字どおり比べる所があれば影響する(E5)。

## Codex への主張

- **E1** `match e { refl => t }` が作る項は、`t` に型が付けば目標の型を持つ(核が検査するので、外れれば断られるだけだが、断られる例がないか)。
- **E2** `match e { }` を受理するのは、両辺の構成子が食い違うときだけ。`e` が成り立つ値が1つでもあれば断る。
- **E3** 照合: 等式の値を開いて比べるとき、関数の意味が違う本体を同じと答えない。特に `learn` の向きを変えたことと、事実どうしの書き換え。
- **E4** 照合は止まる。`learn` の後の `settle` が、事実の輪(`a → t[b]`、`b → u[a]`)で回らない。
- **E5** `--compare` と `--exchange` の答えは、`inject` を `match` に書き換えただけの2つの版で `equivalent` になる。  (3例で確かめた。`cmpt.py`)
- **E6** 以前 `absurd`、`inject` で書けた使い方は、全部 `match` で書ける。

## 通らなくなった Lean の証明

`lake build yuta`、`source-meaning`、`one-link` は通る。`lake build Yuta` は次で止まる。

- `Cases.lean`: `learn` と `shapes` を変えたため(8か所)。
- `Structural.lean` 205行: `fits` に `refl` の行を足したため。
- この2つに依存する証明(`Halts.lean`、`Spoken.lean`、`Typing.lean` など)は、まだビルドされていない。`Halts.lean` と `Spoken.lean` は、なくした `special` を使うので直しが要る。
- `Meaning.lean` は、なくなった場合分けの2行を消しただけで通る。

## 試験

通った: one_limits(等式の例24件を足した)、one、conflict、lex_search、diagnostics、spec_parts、search、SourceGaps、OneReread、source-meaning 1500 と holes 800(違い 0)。
走らせていない: long、tools、copy_host、codegen、ecosystem、layers、OneParser、OneLexer、OneGenerate、Certified、qualified、Research。

例は、`absurd` と `inject` を使う10ファイルを全部書き換えて、one か個別の実行で通ることを確かめた。

良くなった点: `inject` を含む法則は照合が読めず、中身を変えても気づかなかった(SourceGaps の「the same, from a law with inject」)。今は気づく。関数の中でも使えるので、`typed-values.yuta` で `inject` だけを法則に分ける必要もなくなる見込み(未確認)。

## 前からある制限(今回は変えていない)

- `(a, b) == (c, d)` は解かない。`inject` でも断っていた。等式の手続きに組の場合を足せば消える。
- 1回だけ使う値が残っている所の `match e { }` は、`absurd(e)` と同じく断る。`let g: (R) -> N = match e { }; g(r)` と書けば通る。
- 解く部分は `matrix` の後半と重なる。添字の等式の再設計(`../recursion-design.md` の (f))のときに1つにする。
