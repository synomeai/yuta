# 外した書き方と残した書き方

2026-12-27。以前の版で書いたプログラムが読めなくなってもよい、という前提で見直した。基準は1つで、**同じことの書き方が2つあるもの、1つの書き方が2つの意味を持つもの、例のどこにもないものを外す。** 以前の書き方は警告でなく断る。

## 外したもの

| 以前 | 今 | 理由 | 戻し方 |
|---|---|---|---|
| `yuta FILES --run F X`、`yuta FILES --fill`、`yuta --compare`、`yuta --exchange` | `yuta run FILES -- F X`、`yuta fill FILES`、`yuta compare A -- B`、`yuta exchange OLD -- NEW` | 何をするかを決める語が、先頭と末尾の両方にあった。今は最初の1語で決まり、`--` は組の区切りだけに使う | コミット「The first word of a command says what it does」を revert |
| 比較と交換で、新しい版の名前が `State'` | `State@2` | `'` は普通の名前にも使えるので、`Rest'` という型を持つ正しいプログラムを断っていた | コミット「The second of two versions has a number, not a prime」を revert |
| 例の `data Nat { Zero; Suc(Nat); }` | `data Nat { 0; S(Nat) = 1; }` | 数字の書き方ができた後も、同じ数の型が何種類も残っていた。言語の規則は変えていない | 7b401154 を revert |
| `Library L : T { … }`、Spec でないものを埋める `Impl L : M`、同じ Spec の Impl でないものを指す `Proof P : S(I)` | `:` の後ろは Spec の名前。証明の型の引数には同じ Spec の Impl を書く | 見出しが何の意味も持たないのに、黙って通っていた | コミット「Fillers of one Spec use the same Impls, and the counterexamples of Codex」の `moduleP` と `load` の検査を外す |
| `Proof P : S for I` | `Proof P : S(I)` | 証明の型 `S(I)` が、どの実装についての証明かを表す。`Spec (I, P) : S` の組の第2成分の型と同じ書き方になる | `Spec` の見出しで実装と証明を選ぶ変更([research/Choose](../../research/LanguageChoice.md))を revert |
| 1つの Spec の穴を、いくつかの Impl や Proof に分けて埋める | 1つの Impl に型と操作を全部、1つの Proof に法則を全部書く | 2つ目の Impl や Proof は別の候補になる。分けて書けると、どれがどれに対応するかが見出しから分からない | 同じ |
| 小文字で始まるモジュール名(`Library q { }`、`use q;`) | `Library Q { }`、`use Q;` | 型や構成子と同じく、点の前に立つ名前は大文字で始める | コミット「A module starts with a capital letter, as a type does」を revert |
| `A -o B` | `type A -> B` | 「ちょうど1回だけ呼び、1回だけ使う値を中に持ってよい関数」は、宣言 `type` と同じく資源である。`once A -> B` にしないのは、`Merge(N, once L -> L)` の欄の印と読み分けられず、意味も違うため(`once f: U -> P` は1回だけ使う値を持てない)。`type` はすぐ後の矢印1つだけにかかり、矢印がなければ断る。反例探しで、宣言の `type` とぶつかる例はなかった | コミット「A function that is a resource is written type A -> B」を revert |
| `() -> A == A == A` を Lean 版だけが読む | 断る | 文法にない読み方だった(yuta 版は断っていた) | 同じ |
| `fn f(): N`、`0()`、`g[]`、`(x: N,)`、`f(a,)`、`fn() { … }` | `fn f: N`、`0`、`g`、`(x: N)`、`f(a)` | 空の括弧と最後の `,` は、無いものと同じ意味だった。場合が0個の `match e { }` と構成子が0個の `data N { }` は意味があるので残る | コミット「An empty list and a name in a value are refused」を revert |
| 値の組の中の名前と回数 `(once y: x, x)`、`(half: a, b)` | `(x, x)`、`(a, b)` | 読まれるだけで捨てられ、書いた人には効いているように見えた。名前と回数は組の型 `(y: A, B)` に書く | 同じ |
| `inject(e)`、`absurd(e)` | `match e { refl => … }`、枝のない `match e { }` | 自分で書いた `data Eq[T](T, T)` の `match` で同じことが言える。組み込みの等式だけの規則が要らなくなった。2語は普通の名前に戻る | コミット「等式の match を照合の証明と合わせ、inject と absurd を消す」を含むマージを revert |
| 例の `Ring`、`Lending` | `Bounded`、`Shelf.yuta`、`Loans` | 同じ内容の例が2つあった | 同じ |

2026-12-28 に、残っていた次のものも外した。以前の書き方を案内するだけの処理も消したので、上の表の書き方は、ほかの書き誤りと同じ表示で断る。戻すときは、この節を足したコミットを revert する。

| 以前 | 今 | 理由 |
|---|---|---|
| 予約語 `for` | 普通の名前 | 以前の `Proof P : S for I` を案内するためだけに残っていた |
| `-o`、`--run`、`--fill`、`--compare`、`--exchange` の案内 | なし | 同じ。関数の入力が `--run` のときも断っていた |
| `data D(once n: N)`、`data D(index n: N)` | `data D(n: N)` | 添字はいつも型の中でだけ使う。どの語を書いても `index` として読んでいた |
| 型と違う印の `fn(once x) { … }` | 型と同じ印か、印なし | 引数の型を書いたときだけ比べていた |
| `let once (x, y) = p;`、`let erase B(x) = p;` | `let (x, y) = p;` | 印は捨てられていた。1つの名前と `_` の前には今も書ける |
| `match x as _ { … }` | `match x { … }` | 同じ意味だった |
| 穴の名前 `?fn`、`?0`、`?Rest`、`?_` | `?rest` | 見出しの `?order` と同じく、変数と同じ名前だけにした |
| `x@3`、`x@2@2` | なし | 作られるのは `@2` だけ。前は知らない名前として断っていた |
| 自分自身や互いの `use`、2度書いた `use` | 一方向の `use` | [モジュールの参照は一方向](one-way.md) |

断られるようになったもの:

```text
yuta --compare A.yuta -- B.yuta   # usage: yuta FILE.yuta ...
```

```yuta
Impl Move : Exchange { use Tagged'; … }     // Tagged@2 と書く
Library L { data A@2 { B; } }               // A@2 is a name of another version
fn f(g: N -o N): N { g(0) }                 // unexpected character '-'
fn f(): N { 0 }                             // nothing stands before ')'
fn p: (N, N) { (x: 0, 0) }                  // a part of a value has no name and no usage
```

`inject` と `absurd` の書き換え方。等式 `x == x` の場合は `refl` の1つだけなので、`match e` は、両辺が等しくなる場合を調べる。

| 以前 | 今 |
|---|---|
| `absurd(e)` | `match e { }` |
| `let (u, v) = inject(e); rewrite u; rewrite v; t` | `match e { refl => t; }` |
| `f(x, inject(e))` | `f(x, match e { refl => refl; })` |
| `let h = inject(e); t` | `let h: a == b = match e { refl => refl; }; t` |

`rewrite` は残る。`match e { refl => t; }` は変数を置き換えるので向きを選べず、`rewrite` は選べる。

`run` という名前のファイルは `./run` と書く。`Rest'` のような名前は今も使え、比較も交換もできる。

`@2` は比較・交換で2つ目の版を示す。両方に共通の宣言には番号が付かない。

## 残すもの

| 書き方 | 残す理由 |
|---|---|
| `once`、`reuse`、`index`、`erase`、`ghost` | 6つの使い方をそのまま残すと決めた(2026-12-27)。測った結果は次の節 |
| `rewrite e;` と `rewrite <- e;` | 向きが違い、例で254回と32回使われている |
| `(A, B) -> C` と `((A, B)) -> C` | 引数2つの関数と、組を1つ取る関数で、意味が違う |
| `f(x)(y)` と `f(x, y)` | 関数を返す呼び出しをそのまま続けて書けるため。禁じるほうが規則が増える |
| 最後の枝の `;` の省略 | `{ Z => a }` と1行で書くため |
| 本体の前の引数の型の省略(`fn put(s, x) { … }`) | Spec に書いた型を Impl でもう一度書かないため |

## 使い方の語を1つ外すとどうなるか

例から作った44個のプログラムで、語を1つ別の語に置き換えて検査した。例での回数は `index` 44、`once` 10、`erase` 2、`ghost` 2、`reuse` 2。

| 変え方 | 通った数 | 通らないもの |
|---|---|---|
| `ghost` を `index` に | 44 | 受理される範囲が違う。`ghost` は資源の型、数えない法則、消した資源から計算した値を断り、`index` は許す。逆に、`type P { P(erase N, N); }` の消した欄に渡せるのは `ghost` だけ |
| `reuse` を消す | 44 | |
| `index` を消す | 43 | `Indexed.zip`(添字の等式を解く変更で通る見込み) |
| `index` を `ghost` に | 41 | `Count`(法則の中の資源)、`Box`(一般の `T`)、`Indexed` |
| `once` を消す | 41 | `Count` と `Queue` の2つ |

つまり今の例だけなら `ghost` と `reuse` はなくても書ける。それでも残すのは、語を減らすより核と同じ6つの区別がそのまま見えることを選んだためである。印を推論する案は採らない。
