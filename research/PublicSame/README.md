# UK-H68　何が同じなら、何を交換できるか

**処理系・CLI・受理集合の変更なし。** 核は 75d43d72。UK-H67 の記録 474db506 に続く研究。実験は archive/UK-H68 に収めた。

公開範囲を決めるには、操作名に加えて**どの状態から使い始めてよいか**を決める必要がある。
例えば、開始から決して作れない状態にも移行先が必要なら、開始からの全テストに合格しても交換できない。
以下はこの区別を現行 CLI、独立な全探索、Lean の順で調べた結果である。

## 先に見つけた反例

[cli.py](cli.py) が一時ディレクトリに Spec、実装、移行、観測用の Library を書き、実際の yuta を呼び出す。
最初は法則なしで検出し、回帰試験では全例に共通する法則とその証明を加えた。

```text
Spec M {
  data Bit { L; H; }
  data State;
  fn begin: State;
  fn step(s: State, x: Bit): State;
  fn out(s: State): Bit;
  law initial: out(begin) == L;
}
```

単一状態機 S は常に L。機械 D は L で始まり、H を受け取ると以後 H。機械 U は L と H の各状態が自己ループし、開始は L。全例で実装を添えた compare は equivalent。

| 旧 → 新 | 開始からの全入力列 | 移行の存在 | 指定した候補での exchange |
|---|---|---|---|
| D → S | H の後で異なる | なし | unfinished |
| U → S | 一致 | 旧 H に行き先なし | unfinished |
| S → U | 一致 | あり | L に移して exchangeable |
| D → D | 一致 | あり | 状態を逆転させると unfinished |
| D → D | 一致 | あり | 恒等移行と対角関係で exchangeable |
| D → D | 一致 | あり | 恒等移行でも全組を関係させると unfinished |
| S → 出力が両方 L の二状態機 | 一致 | あり | 両状態を関係させると exchangeable |

最後の例では新状態 0 が入力 L で 1 に移る。旧状態の移行先は常に 0 なので、次状態まで移行関数と厳密に可換であることを要求すると正しい交換を落とす。
unfinished はその探索で証明が完成しなかったという結果。上表の「なし」は出力が異なることから別途従う。

逆向きも調べた。関数 f だけを持つ Spec と、それに f(x) == L を加えた Spec は、両方に定数 L を実装でき、exchange は exchangeable。
Spec 単体の compare は恒等関数と入力 H を反例として weaker を返す。実装付きの compare は undecided。
この二つの呼び出しを混同しない。さらに M の実装に別の Library を追記すると、M の表を変えずに核の A.out の参照位置を変えられた。

## 全探索と証明の対応

開始を状態 0 に固定し、入力と出力が各2種類の、ラベル付き1〜2状態の全域決定的機械を重複除去せず列挙した。1状態が2個、2状態が64個。
[exhaust.py](exhaust.py) は各状態対から幅優先で最短の識別列を探す。別に全関係と全移行関数を列挙し、四つの義務を直接照合した。
[Scan.lean](Scan.lean) は同じ順序で Lean 判定器を実行する。各状態対の所属、初期一致、移行可能性を全件突き合わせた。CLI に対する全探索ではない。

| 検査 | 件数 |
|---|---:|
| 有向の機械対 | 4,356 |
| 関係と移行関数の候補 | 263,688 |
| 初期出力が同じでも後で区別できる対 | 1,272 |
| 全入力列で初期状態が一致 | 906 |
| 全旧状態の移行が可能 | 746 |
| 初期一致だけで移行不能 | 160 |
| 移行可能なうち逆向きが不能 | 136 |
| 判定器間の不一致 | 0 |

最短識別列の最大長はこの範囲で2。長さ2を一般の打ち切り条件には使えない。より長い鎖の終端だけ出力を変えれば任意の有限上限を超える。

### 公開操作から定まる商

[Public.lean](Public.lean) の機械と表現関係は [B64D](../B64D/Representation.lean) の Machine と Laws を使う。
Laws は開始対を含み、入力ごとに関係を保ち、関係する状態で出力が等しいことを要求する。
任意の状態 x, y に開始点を移せば、表現関係が存在する条件は、その二状態から全入力列の後の出力が等しいことになる（agree_iff）。

異なる型 X, Y の直和に、同じ入力を送る系を置く。
x ≈ y を「任意の有限入力列の後で out が等しい」とすると、same はこれが UK-H66 の Same と同値であることを示す。
空列で今の出力を調べ、先頭の入力を一つ外すと後続の同値を得る。逆向きは列についての帰納法による。
公開クライアントが begin から step で状態を作り、out で見る場合を扱う。

[Versions.exchange](../../Yuta/Surface/Versions.lean) が M に生成する四つの法則の全文を CLI 試験で照合した。
全域の表に対する Exchange では、B64D.Representation が持つ関係 R とその証明 Laws を使い、全旧状態 x で R(x,f(x)) を要求する。
開始対が同値なら、Laws を満たす最大の関係は ≈ である（agreeLaws、greatest）。従って次の違いが生じる。

| 問い | 必要十分条件 | 定理 |
|---|---|---|
| 指定した f と R が使えるか | 四つの義務の全て | witness_iff |
| 指定した f に合う R があるか | 開始対が同値、かつ全 x で x ≈ f(x) | fixed, move_iff |
| 何らかの f と R があるか | 開始対が同値、かつ全 x に x ≈ y となる y が存在 | possible, correct |
| 全旧状態が開始から到達できる場合 | 移行の存在と開始対の同値が一致 | reachable |

最後の行では旧状態を作った入力列を新側で再生すればよい。新側の全状態が到達可能である必要はない。
到達可能性は十分条件に過ぎず、到達不能でも同じ挙動の移行先さえあればよい。
商で言えば旧側の挙動集合が新側に含まれ、開始点も一致することが移行の条件。両方向の移行で集合は等しくなる。

有限判定は全状態対から始め、出力が違う対や後続を失った対を除く。各回で真に短くなるか停止する。全入力を列挙する Enum.full が必要。
exactPairs は同値な対が一度も消えず、停止時には残りが閉じることを証明する。表はリストなので大規模な系での速度は保証しない。
check は初期一致と移行の存在を順に返す。pairs から各行の相手を一つずつ選べば移行表になる。checkMove と checkWitness は候補を個別に検査する。

### 法則と実装

[Tests.lean](Tests.lean) の laws は、同じ公開挙動空間の非空な二つの許容集合について、両側から任意に一つずつ選んでも必ず等しい条件が、集合が等しくかつ単集合であることと同値だと示す。
ここでいう許容集合は実装を公開挙動に射影した像である。法則の相互導出を探す [Compare.lean](../../Yuta/Surface/Compare.lean) の証明探索の完全性は仮定しない。
法則の同値から実装の一致を使いたいなら、その法則が公開挙動を一意に定める根拠が別に要る。

## 全リンクに対する実用的な十分条件

[Kernel.lean](Kernel.lean) は UK-H66 の Link.sys 自体を対象とする。KernelTest.check は宣言ログ、項目、既知のセルと深さ、level、bodies、needs と、各宣言に保存した使用量と命令を比較する。open_ は捨てる。セルの閉性は項から一意に決まるため、比較のために調べ直す必要はない。保存した命令を比較するときにはその遅延生成が実行される。
遅延セルの値と型を読み、ハッシュ表は内部の順序まで含めて比較する。ハッシュ値の一致に依存しない。順序違いや無関係な差を許す最小判定ではない。
cacheStable は open_ を取り替えても現在の全項の観測が等しく、任意の相手・改名・変換・穴充足について左右のリンクの成功を互いに模倣できることを示す。
sound により肯定結果が Same を含意する。これだけで Surface の追記、穴探索、Source.code 全体の同値までは言えない。

[Probe.lean](Probe.lean) は実際のファイルを parse、certify、release して比較する。same は十分条件成立、different lookup は反例となる名前、unknown は未判定。終了値 0 は比較が実行できたことを表す。入力エラーは 2。
[Certificate.lean](Certificate.lean) は一般の非決定的な系でも、各状態の出辺を全て列挙できるなら有限関係を双方向に検査できることを示す。無限個の相手から一部だけを試す使い方には適用できない。

## 再現

archive/UK-H68 のルートで実行する。

```sh
lake build yuta Tests.SpecBoundary research.PublicSame.Tests research.PublicSame.Scan research.PublicSame.Probe
for f in research/PublicSame/*.lean; do lake env lean -DwarningAsError=true "$f" || exit 1; done
python3 research/PublicSame/cli.py
python3 research/PublicSame/exhaust.py
python3 Tests/layers.py
lake env lean --run research/PublicSame/Probe.lean examples/Count.yuta -- examples/Count.yuta
```

**境界**　一般の Spec を自動的に有限表へ変換していない。表と生成法則の対応は M の生成結果を固定した試験で確認した。
任意の依存型・複数の抽象型・部分計算・資源制約を含む Spec の完全な意味論や、Lean 側の移行関数を必ず yuta の項で書けること、証明探索が必ず成功することは示していない。
実装に採用する際は compare の法則判定、開始からの挙動、全状態の移行、提出した証明の検証を別々に報告するのが安全である。
