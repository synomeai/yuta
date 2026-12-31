# 一般定理を使って実装を交換する

2026-12-29。試作はソース、実行コード、記憶域の三つに分けた。
一番大きな成果は、**生成器に map や append の知識を入れず、同じ処理で融合と不要な走査の除去ができた**こと。
三つの層を通したコンパイラの正しさはまだ示していない。通常の yuta run の動作は変えていない。

## 試す

リポジトリのルートで次を実行する。

```sh
sh research/Optimization/test.sh
```

生成物を見るには、上のビルド後に次を実行する。

```sh
d=research/Optimization
out=$(mktemp -d)
lake env lean --run "$d/Derive.lean" "$d/Fusion.yuta" before auto > "$out/generated.yuta"
.lake/build/bin/yuta "$out/generated.yuta"
.lake/build/bin/yuta run "$out/generated.yuta" -- beforeFast 'Cons(Off,Cons(On,Nil))'
```

## 1. yuta の等式を実装と証明の両方に使う

[Fusion.yuta](Fusion.yuta) に利用者が書くのは二つの一般定理と、交換前の関数。
例えば、入力が空なら反射律、Cons なら残りへの帰納法で次を示す。

```yuta
law fuse[T,U,V](index f: T -> U, index g: U -> V, xs: List[T]):
    map(g,map(f,xs)) == map(fn(x) { g(f(x)) },xs) {
  match xs {
    Nil => refl;
    Cons(x,r) => rewrite fuse(f,g,r); refl;
  }
}
```

[Derive.lean](Derive.lean) は閉じた Spec を検査し、指定された関数の本体を法則の左辺に照合する。
auto では宣言順に候補を試す。推定した代入を右辺に施して関数を作り、同じ代入を法則の引数順に並べて証明を作る。
次は実際の出力の抜粋。

```yuta
fn beforeFast(xs: List[Bit]): List[Bit] { map(fn(x) { flip(clear(x)) }, xs) }
law beforeCorrect(xs: List[Bit]): before(xs) == beforeFast(xs) { fuse(clear, flip, xs) }
```

| 元の本体 | 選んだ定理の適用 | 生成した本体 |
|---|---|---|
| map(flip,map(clear,xs)) | fuse(clear,flip,xs) | map(fn(x) { flip(clear(x)) },xs) |
| map(clear,map(flip,xs)) | fuse(flip,clear,xs) | map(fn(x) { clear(flip(x)) },xs) |
| append(xs,Nil) | rightUnit(xs) | xs |

照合器は信頼しなくてよい。元の関数を残し、新旧を引数ごとに比較する法則を追加し、印字後に再度 parse、certify、close、Module.same を通す。
これは関数の外延的な等式を公理として追加せず、すべての入力に対する出力の等式を要求する方法である。
交換後の関数は別名で呼び出す。既存の呼び出し箇所の一括変更、状態の移行、CLI の exchange 操作は行わない。

**限界**　単一 Spec、単相の対象関数、根での一方向の一段書き換え。左辺は名前と呼び出し、変数の代入先は名前。
右辺には型注釈のないラムダも許す。束縛名が代入と衝突すれば保守的に拒否する。
型引数の推定は yuta に任せる。証明そのものの発明や速度順の順位付けはしない。
今回の具体例の証明を穴にした予備試験では既存の fill の既定予算で解を得られなかった。
探索の一般的な限界を示す結果ではない。

## 2. Machine の実装交換を一度だけ証明する

[Optimize.lean](../../Yuta/Surface/Optimize.lean) は既存の [Keeps](../../Yuta/Kernel/Runs.lean) を使う。
Refines a b は、どの深さ n と環境 g でも a が値 v を返せば b も同じ深さで v を返すという関係。
深さ不足の失敗まで保存すると、呼び出しを消して浅い深さで成功する変換を禁止してしまう。

- Rule は候補発見と、すべてのヒットについての Refines の証明を持つ。失敗時は元のコードに戻る。
- argument は恒等関数の呼び出し、外側の変数だけを返す関数、消去済みの値を返す関数を扱う。外側の変数では束縛を一つ除いた添字に直す。
- projection はその場で作ったペアを分解して片方だけを返す式を、選ばれた式に変える。slot 0 が右、slot 1 が左。
- descend_safe、sweep_safe、safe が文脈への持ち上げ、任意の規則列、任意の巡回深さをまとめて証明する。個々の規則に再帰的な巡回や合成の証明は要らない。
- prepare は呼び出すことが決まったクロージャの本体を一度だけ変換する。prepare_agrees により、異なる深さで新旧がともに成功しても結果は一致する。

戻り値のクロージャにはコード自体が入る。値の同一性を要求するため、返すラムダの中には降りず、直接適用するラムダの中だけを変える。
elim の対象は変えるが、枝の関数には降りない。これを一般化するには、関数を対応する引数への適用結果で比較する関係が必要。
またこの証明は純粋な [Machine](../../Yuta/Surface/Machine.lean) 上のもの。外部操作を伴う評価器で未使用引数を省略してよいという証明にはならない。

### 既存の表引きへの適用

[Table.lean](Table.lean) の lookup_map は、失敗し得る関数をリスト全体に適用できた場合、各位置の読み取りを元の関数の適用に戻せるという一般定理。
これを [Fast.tabled](../../Tests/Host/Fast.lean) の実際の定義に適用した。
tabled_run は型の位置と有限な大きさが一致し、表の生成が成功した場合に、範囲外を含めた添字ごとの検索を記述する。
tabled_correct は範囲内の全 i と値 v について、表が v を返すことと、作成時の Tables と limit で元の関数が v を返すことの同値を示す。
置換後に演算表を拡張した場合の保存、型から表現への対応、Fast と Machine の一致は仮定から出ない。
これは特定の表を試験入力だけで比較する方法より強く、Fast 全体の正しさより狭い。

## 3. メモリを上書きできる条件

[Storage.lean](../../Yuta/Ownership/Storage.lean) の Store は全アドレスを同じ型の一つの値に対応させる。
観測するのは返り値と生存する参照からの読み取り全部。返り値の番地を比較できないと仮定する。
このモデルでは次の必要十分条件が成り立つ。

> 新規確保と上書きの観測結果が等しい ⇔ その番地を後で読まない、または書く値が元の値と同じ。

choose_safe は後で読む可能性があれば新規確保する方策を証明する。
番地 3 に false があり、残る参照が [3,3] のとき true で上書きする反例も検査した。
変数を線形に使っても、別の変数やクロージャに同じ番地が残らないことは別の証明を要する。
ここでは生存参照を入力として与えた。実ヒープの到達可能性、レイアウト、解放、並行アクセス、アロケータの失敗は未モデル化。実際の破壊的更新は行っていない。

## 4. 4処理系のどこを採用するか

以下はソース読解。4処理系間の速度比較は行っていない。括弧内は確認した Git blob の先頭、Lean はプロジェクト指定版。
ブランチへのリンクは後で移動することがある。

### Blood

[check.blood](https://github.com/anomalyco/blood/blob/dev/compiler/own/check.blood#L288-L310)（efdc61b1）では check_fill_op が格納先の経路、変更権限、取り出した場所への書き戻しを検査する。
同ファイルの check_call_or_intrinsic_op（361行以降）では、BufSet を別途扱う。線形な要素を上書きして失わないように、取り出しと書き戻しの組かを調べる。
[strict_tests.blood](https://github.com/anomalyco/blood/blob/dev/compiler/own/strict_tests.blood#L198-L235)（12d3e90f）は、構造体を経由して複製した参照にも借用元が残る場合をテストする。Strict のテストを全モードの保証とは見なさない。

yuta では [Mode.live](../../Yuta/Kernel/Mode.lean) が linear と reuse の両方で true になる。
これは消去の判断には十分で、所有権の判断には足りない。型付け導出と命令をつなぐ対応表に、束縛の使用量、消費した場所、閉包の捕捉元を残すのが次の課題。

### Lean 4.37.1

[ResetReuse.lean](https://github.com/leanprover/lean4/blob/v4.37.1/src/Lean/Compiler/LCNF/ResetReuse.lean#L70-L106) の mayReuse は size、usize、ssize を比較する。最初はコンストラクタ名の接頭辞も制限し、後で緩める。
[ExpandResetReuse.lean](https://github.com/leanprover/lean4/blob/v4.37.1/src/Lean/Compiler/LCNF/ExpandResetReuse.lean#L220-L238) は共有フラグで新規確保と再利用を分け、両経路に共通の後続処理を作る。

yuta でも候補の選び方、表現の互換性、排他性の根拠を分けたい。候補の優先順位を変えても正しさの証明を流用できる。共有判定の根拠がない間は確保を残す。

### Koka

[Parc.hs](https://github.com/koka-lang/koka/blob/dev/src/Backend/C/Parc.hs#L557-L580)（fcf6b9a5）の useTName は後でも使うか借用中なら dup を生成し、最後の所有された使用では省く。
[ParcReuse.hs](https://github.com/koka-lang/koka/blob/dev/src/Backend/C/ParcReuse.hs#L258-L353)（44bf90f4）は再利用候補を大きさ別に持ち、分岐後は共通して利用できる候補に絞り、割当時に候補を取り出す。
[kklib.h](https://github.com/koka-lang/koka/blob/dev/kklib/include/kklib.h#L809-L822)（bf8ba4a0）は drop 時に参照カウントの特殊な状態も判別する。

yuta の共有可能な値は分岐ごとの最終使用を調べる余地がある。型が reuse だから常に共有されているとも、線形だから格納先が必ず排他的とも仮定しない。

### Futhark

[Fusion.hs](https://github.com/diku-dk/futhark/blob/master/src/Futhark/Optimise/Fusion.hs#L125-L146)（32ba3f91）は依存グラフ上で融合候補を絞り、探索予算を使い、融合で消費対象が増えれば必要なコピーを補う。
[TryFusion.hs](https://github.com/diku-dk/futhark/blob/master/src/Futhark/Optimise/Fusion/TryFusion.hs#L243-L264)（0e7aa077）は幅の一致を要求し、別の利用者が必要とする中間出力を残す場合も扱う。

今回の fuse は中間リストを他から参照しない入れ子の式だけに適用した。
共有された中間値を持つ式を展開すると、走査や割当を増やし得る。等式の検査とは独立に使用回数、再計算、残す出力を評価すべきである。

## 5. 実測と反証

[テスト](test.sh) は3件の生成結果を再検査し、各3入力で新旧の CLI 出力を比較する。
定理の左辺が合わない場合、ラムダが代入先を捕捉し得る場合を拒否する。生成後に flip と clear の順序だけを逆にしたファイルは yuta の型検査で拒否された。
Lean の safe、prepare_agrees、tabled_correct、criterion の公理は propext、Classical.choice、Quot.sound。

[Bench.lean](Bench.lean) を lake env lean --run で実行。128要素の Off のリストを一度作り、検査、ロード、変換、表示を時間から除外。
各組の Machine.view の一致を確認してから enter を計時。各5組で順序を交互にし、走査は各100回、局所規則は各5000回の1呼び出しあたりの中央値。3回の測定で実行時間にばらつきがあったため全て載せる。

| ケース | 1回目 交換前 → 後 | 2回目 交換前 → 後 | 3回目 交換前 → 後 |
|---|---:|---:|---:|
| map 2回 → 1回 | 3.185 → 2.216 ms | 7.279 → 4.936 ms | 4.311 → 2.656 ms |
| append(xs, Nil) → xs | 1.127 ms → 0.731 µs | 2.558 ms → 0.733 µs | 1.488 ms → 1.687 µs |
| 人工的なペアの射影と恒等呼び出し → slot | 4.836 → 1.489 µs | 5.457 → 1.254 µs | 6.769 → 1.767 µs |

append の後者は既存の値を返すだけで、リストの表示も複製も含まない。
測定結果をネイティブ実行、CLI 全体、別の入力の速度予測には使えない。ピークメモリと割当回数は未測定。

## 結論

等式の具体化、局所変換の合成、再利用の条件付き正当化には一般定理を使えた。
定理の発見、探索の順序、速度の選択、参照の生存解析、レイアウトの判定には別の処理が残る。
次の課題は [Fast.find](../../Tests/Host/Fast.lean) の算術演算の認識。表引きとは違い、任意の桁数についての帰納法が必要になる。
Fast.Value の数や配列片は Machine.Value と構造が異なるため、今回の値の同一性をそのまま使えない。
[表現の設計](../../docs/surface/machine.md) にある intro と out の関係で対応する値を定め、定理の適用条件を作るのが次の一歩になる。
