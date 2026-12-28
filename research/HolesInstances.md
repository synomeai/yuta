# 同じ Spec を何回でも埋める(設計と主張、2026-12-27)

実装はしていない。main 03f7a45 の上で考えた。Codex に渡す主張は `HolesInstancesClaims.lean`(文だけ、コンパイルは通る)、反例を探してほしい形は最後の節。

## 今の形と困ること

`Spec Machine` は、プログラム全体で1つの文脈 `Δ` である。埋める射 `σ : Γ → Δ` も1つしか選べない。

- `Count` と `Flip` の両方で埋めると `Machine is filled twice` と断る(Link.lean)。
- `Histories`(どの機械でも成り立つ法則)は、1つのプログラムで1つの機械にしか使えない。
- `yuta compare` と `yuta exchange` は2つの版を並べるために、片方の名前に版の番号 `@2` を付ける(Versions.lean)。以前は `'` を付け、`Rest'` という名前が既にある正しいプログラムを断っていた。

## 形

検査した部品は判断 `Δ ⊢ P` で、使うことは代入 `σ* P` である。**`use` ごとに `σ` を書けるようにし、書かないときは今と同じ1つの `σ` にする。**

```text
use Machine;                         // 今と同じ。Γ に Δ の写しを1つ置く
use Machine as A;                    // 写しをもう1つ。A.State、A.step
use Machine = Count as A;            // 写しの代わりに Count。中身は見えない
use Histories(Machine = A) as H;     // A の上の Histories。H.follows
```

構文は案で、決めたいのは次の意味である。

1. **実体の名前は射で決める。** 実体は (モジュール, σ) で、`as` は書くときの短い名前にすぎない。同じ `Count` を `A` と `B` で使えば `A.State` と `B.State` は同じ型になる。`as` ごとに新しい型を作る形(generative)にはしない。部品は値で、作るたびに変わる状態を持たないので、分ける理由がない。分けると、`Histories` と別の Library が同じ機械を使ったとき、2つをつなげられない。
2. **隠すのは検査の時である。** `use Machine = Count as A` と書いた利用者も、`A` の穴を変数とした文脈で検査する。`Count` の中身は、つなぐときに初めて入る。`Count` と `Flip` の状態がたまたま同じ型でも、利用者がそれを使った項は検査の時点で断られる。
3. **順番は実体の間の依存で決める。** 今は Spec の名前の間で決めている(`order`)。`Impl Twice : Machine { use Machine = Count as M; … }` は、`Machine` が `Machine` に依存するように見えるが、実体の間では循環しない。`Impl X : Machine { use Machine = X … }` は循環なので断る。
4. **穴を持たない型は1つのまま。** Spec の中の `data Page { A; B; C; }` は `Δ` に依存しないので、どの実体でも同じ型である。`data History { …; Then(History, Op); }` は `Op` に依存するので、実体の間で違う。核の族は、必要な穴を引数に持つ閉じた形(`Kernel.closed`)なので、この区別は既にできている。

## 核は変えなくてよい見込み

`OneContext.linkAll` は、部品 `is` を任意の `out` の後ろに置く。名前(`rename`)と埋めるもの(`fills`)は引数である。`HolesInstancesTwo.lean` で、`Machine` と `Histories` を1回だけ検査し、`Kernel.link` を2回呼んで確かめた。

```sh
lake env lean --run HolesInstancesTwo.lean     # 処理系をビルドした checkout で
```

- 項目は 24、37、50 と増え、穴は残らない。
- `Histories.follows` は、片方が `Count.State`、もう片方が `Flip.State` についての法則になった。族 `Histories.History` は1つで、引数だけが違う。
- 同じ長さ2の履歴を計算すると、`Count` は `One`、`Flip` は `Off` になる(期待どおり)。

これは1つの例での確認で、証明ではない。

## 消えるもの

- `is filled twice` の拒否、`fillers : List (String × String)`、`key.startsWith (spec ++ ".")` による所有の判定。
- `yuta exchange` は「同じ `Δ` への2つの射 `old`、`new`」になり、交換の法則は `use Queue = old as A; use Queue = new as B;` の上の普通の Spec になる。`second`、`moved`、付け替え後に読み直して意味を比べる処理、`is already a name` が要らない。2つの版で共通の宣言が同じ型であることは、上の4から出る。

**ただし版の番号は、これだけでは消えきらない。** `yuta compare` や、Spec の文面も変わった `yuta exchange` では、`Machine` という名前のモジュール自体が2つある。これは同じ `Δ` への2つの射ではなく、2つの文脈 `Δ₁`、`Δ₂` である。宣言のキーに「どの版か」の欄が要る。名前の計画(declarations/names/PLAN.md)の段階3で、キーを文字列でなく値にするとき、その値を (版, モジュール, σ, 名前) にすれば、両方が1つの仕組みになる。文字列のキーのまま実装すると、`'` が `Count/` に替わるだけなので、**段階3の後に実装する。**

## 主張(HolesInstancesClaims.lean)

1. `whole`: 閉じた `out` に、穴を全部埋めてつなげば、閉じている。
2. `keeps`: 後からつないだ実体は、前の実体の値を変えない。
3. `coherent`: 実体の値は、穴に入る値だけで決まる。つなぐ順番や `as` の名前によらない。
4. `client`: 2つの写しの上で検査した利用者は、どう埋めても検査し直さずに受理される。
5. `apart`: 検査の文脈では、別の写しの穴は等しい型にならない。

「隠した型が混ざらない」は4と5を合わせた言い方である。閉じた後に `A.State` と `B.State` が計算で等しくなることは許す。

## 反例を探してほしい形

核ではなく、名前と変換の側に出ると予想する。

1. 同じ Impl を2つの名前で使う。`Histories` と別の Library が同じ機械を使い、利用者が両方の結果をつなぐ(ひし形)。
2. `type State;`(資源)の Spec を、片方は `data`、もう片方は `type` で埋める。族の表は「引数が複製できる型か」(`need`)を族ごとに持つ。片方の実体で要るものが、もう片方で要らないときに、1つの族で足りるか。
3. 型引数のある Library を、2つの実体で、同じ型と違う型の両方で使う(`List[A.State]`、`List[B.State]`、`fits` に当たる形: `data T { C(List[Op]); }`)。
4. Impl が同じ Spec の別の実体を使う(`Twice`)。循環する場合に必ず断ること。
5. 使用回数。法則だけが使える法則(`index` の穴)を、2つの実体で違う使い方の証明で埋める。
6. 構成子の短い名前。`A` と `B` の両方に `Then` があるとき、期待される型がない所で、黙って片方を選ばないこと。
7. 矛盾した法則の Spec を片方だけ埋めずに残したとき、もう片方の実体について空の型の証明が閉じた項として残らないこと。

1、3、6 は実装がないと走らせられないので、`HolesInstancesTwo.lean` のように `Kernel.link` を直接呼ぶか、名前を手で付け替えたソースで試す。
