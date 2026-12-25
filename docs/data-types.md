# 自然数・リスト・木で試す、yuta で関数を組み立てる力

> この文書で使うコマンド(`yuta-old`、`yuta-gen`)とファイルの一部は、以前の構文と一緒に 2026-12-25 に外した。タグ `archive/yuta-old` で読める。[外したものと代わり](removed-commands.md)

> この文書で使うファイルやコマンドの一部は、旧核と一緒に 2026-12-25 に外した。タグ `archive/old-kernel` で読める。[外したものと失われた機能](removed-commands.md)

一番小さな例は自然数の倍算。自然数をゼロと「一つ増やす」で表す。たとえば 2 は `Succ(Succ(Zero))` になる。

```yuta
fn twice(n) {
  fold n {
    Zero => Zero;
    Succ(doubled) => Succ(Succ(doubled));
  }
}
```

`case` で `Succ(k)` と書くと k は一つ小さい元の数。`fold` では再帰する位置に、すでに小さい入力を処理した結果が来る。上の doubled はその数を二倍した値。同じ仕組みで、木の左右を反転するときは、反転済みの子を入れ替えるだけで済む。

## 実行する

| ファイル | 定義と操作 |
| --- | --- |
| Nat.yuta(`Examples/Data/Nat.yuta`) | 1 を足す、0 で止まる前者、倍算、2n+1 |
| List.yuta(`Examples/Data/List.yuta`) | List(A) を Bit に具体化。先頭二要素の交換、各要素の前に On を挿入、二度交換 |
| Tree.yuta(`Examples/Data/Tree.yuta`) | 節点に Bit を持つ二分木。左右反転、右回転、二度反転。左の子が空なら右回転は元の木を返す |
| Spine.yuta(`Examples/Data/Spine.yuta`) | 順序を保ったままリストを右に伸びる木に変換 |
| BitLength.yuta(`Examples/Data/BitLength.yuta`) | Off と On を別々の構築子で表した列の長さ。List(Bit) とは別の型 |

リポジトリのルートで実行する。

```sh
lake build yuta-old research.RecursiveReplay
Y=.lake/build/bin/yuta-old
$Y run Examples/Data/Nat.yuta twice 'Succ(Succ(Zero))'
$Y run Examples/Data/List.yuta swapFirst 'Cons(On, Cons(Off, Nil))'
$Y run Examples/Data/Tree.yuta rotateRight 'Node(Node(Empty, On, Empty), Off, Empty)'
$Y run Examples/Data/Spine.yuta 'Cons(On, Cons(Off, Nil))'
$Y run Examples/Data/BitLength.yuta 'PutOn(PutOff(End))'
$Y verify Examples/Data/Tree/{Spec,Impl,Proof}.yuta
python3 Tests/data_types.py
lake env lean research/DataMirror.lean
```

## 保証を分けて読む

- 試験(`Tests/data_types.py`) は 5 ファイルを check し、独立に計算した期待値と CLI の出力を比較する。自然数 0〜5 で 24 件、長さ 0〜3 の全ビット列で 75 件、節点数 0〜3 の全形状と全ラベルで 153 件。有限の 252 件である。
- 前者(`Examples/Data/Nat/Spec.yuta`)、交換(`Examples/Data/List/Spec.yuta`)、回転(`Examples/Data/Tree/Spec.yuta`) は対象関数を取り出して verify に渡す。合計 8 本の分岐等式で変数のまま残した裾や部分木も扱う。交換を恒等関数に変えると check は通り、verify は exchange で拒否する。回転による中順走査列の保存までは述べていない。
- `research/DataMirror.lean` は実際の Tree.yuta を読み、二重呼出しの形を確認し、同じ fold に別名を付けて B3.2d の証明器(`research/RecursiveReplay.lean`) に渡す。生成された二つの表について、任意の Built 入力と十分大きな評価予算で元に戻る証拠を含む結果が返ることを Lean で確認した。元の呼出し列全体とこの変換の同値性は未証明。恒等関数も二度で元に戻るが、左右反転の配置検査には落ちる。往復法則だけで意図を定めるのは弱い。

## どこを直すか

同じ試験で拒否理由も固定した。いずれも現行の Rows 経路の観測で、論理核の表現不可能性を示すものではない。

| 書こうとしたもの | 観測 | 設計上の判断 |
| --- | --- | --- |
| add(n, m) | 二引数目の前で閉じ括弧を要求 | 複数引数と再帰しない値の受渡しを扱う |
| twice の枝で increment(increment(doubled)) | 宣言済みの increment が未知の構築子になる | 関数本体と枝で名前解決・項検査を共有する |
| List(Bit) の長さ | Cons(x, n) で x を捨てると線形性違反。Off と On で枝を分けると Cons の重複 | payload を枝内で明示的に分解して消費できるようにする |
| ラベルなしの木の節点数 | Succ(add(l, r)) では add が未定義 | 二つの再帰結果を結合する関数が必要。枝内呼出しの制約は上の increment で独立に再現 |
| 同じ交換を List(A) の関数として宣言 | 型 A が未束縛 | 型宣言の仮引数は関数のスコープにない。関数にも型を束縛する場所が要る |
| 自然数の恒等関数を case と fold で書く | 同じ等式と証明でも fold だけ equation proofs require case | 再帰結果についての仮定を枝の証明文脈に渡す |

### 最初の変更は、分岐の中で検査済みの関数を使えるようにすること

Rows(`YutaLang/Rows.lean`) と [B2.7](b27.md) の単項呼出し列は関数同士をつなげる。一方、枝の右辺は構築子と束縛変数を中心に解釈される。これでは部品を再利用するために実装を枝へ書き写す必要がある。

まず枝の変数と再帰結果を型付き局所文脈に置き、構築子・変数・既存関数の適用を同じ手順で解決する。最初は既に検査した非循環の関数だけを呼べればよい。生成器も同じ文脈に対して候補を提出する。適用のたびに消費を合算し、mirror が右の子を二度使う負例は引き続き拒否する。関数本体を展開せずに呼べるよう、[B4.5](b45.md) と同じく参照先の宣言と使用した保証を記録する。

### 次は加算と長さを別々の合格条件にする

加算の難所は第二引数 m の所有権。ゼロの枝だけを初期値として一度 m で埋め、各ステップは直前の結果に Succ を付ける。一般の木では空の葉が複数あるので、葉ごとに同一の線形 m を配る規則は危険。**引数を増やしても、繰り返す枝が外側の線形値を自由に捕捉できてはいけない。** 最初は初期値を一度だけ渡す方式か、必要な処理を値として返して最後に一度適用する方式を比較する。

長さの難所は要素の扱い。Bit は Off と On のどちらでも空のフィールド列まで分解できる。これを利用し、長さの計算で Bit を明示的に消費する。任意の A に一般化するなら要素を消費する操作を引数で要求するか、元の列を返すか、借用で読むかを仕様で選ぶ。OS の待ち行列を数えるだけで再開権限を失う設計は避けたい。BitLength は表現を変えれば計算できることを示す対照例である。

### 証明と実行を同じ定義に結びつける

Laws(`YutaLang/Laws.lean`) の分岐等式に、構造的に小さい入力についてだけ帰納仮説を与える。最初の目標は同一の mirror 宣言に対して、空と節点の計算規則、二度反転の帰納証明を確認すること。今回の別ファイルへの抜き出しや別名への変換を不要にする。さらに List と Tree を一度だけ宣言し、別ファイルの fromList から同じ宣言を参照して結合できることを試す。

この順なら新しい原始規則を先に増やさず、どの段階で既存の消去・使用量・実行表の表現が足りなくなるかを切り分けられる。
