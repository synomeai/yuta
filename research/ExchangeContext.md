# 何を一緒に移せば、使い方を保存できるか

**処理系・CLI・受理集合の変更なし。** 75d43d72 の核と、UK-H68 の記録 cd352b4b を基礎とする。実験タグには UK-H67 の Closure と UK-H68 の Public.lean をそのまま含めた。

**個々の値の観測商を集めるだけでは交換を導けない。** 型、添字の依存、共有する変数、許される需要を固定した文脈ごとに、環境を全クライアントへの応答で同一視する。この商の像の包含から、以下の全域・有限引数の模型で交換と再利用を導ける。任意の yuta ソースに対する完全性は未証明。

## once はどこにあるか

[Mode.lean](../Yuta/Kernel/Usage/Mode.lean) の引数モード pass linear は、使用量の下限も上限も 1。1 は二成分とも一回という需要である。[ExchangeContextResources.lean](ExchangeContextResources.lean) の exactlyOnce と distinguishes で次を現行核に対して証明した。

- Fits (.pass .linear) u が成立する必要十分条件は u = 1。
- 現行の六モードで、需要 1 を許し需要 0 を禁じるモードはこれ一つ。したがって他の五つのいずれか一つで代用すると許可集合が変わる。

これは六モードを固定した識別結果。任意の符号化で専用の構文や構成子を持つ必要性までは意味しない。
UK-H67 の [Cut.forced](PrinciplesClosureCut.lean) が決めるのは、線形性と境界条件の下での合成 a・v + u である。どの需要を許可するかは別に指定する。
kernelGap は旧実験の同じ簡約結果と異なる最終判断を直接参照する。式を先に簡約してから課金を復元する設計では区別を失う。

実際の関数では各経路で一回にする。Pair(t,U) は通り、Pair(t,t) と Pair(U,U) は拒否される。分岐ごとに一回なら通り、片方だけ違えばその枝が診断される。ここで U は新しい Token。三式の結果は t が U のとき同じ。
これはソースの出現回数や機械のメモリアクセス回数の主張ではない。実行されない法則の中では同じ値を複数回参照できる。関数中でのその証明の利用には別の制約がある。[言語仕様](../docs/language.md) を参照。

## 先に探した反例

1. 二つの抽象型 Left, Right と二引数 see。旧側を XOR、新側を OR とする。出力集合は同じ。旧入力の組ごとには合う新入力がある。しかし OR の偽は両引数が偽のときだけで、XOR の二つの対角を満たすと、両方の移行関数が定数偽になってしまう。非対角を満たせない。[ExchangeContextJoin.lean](ExchangeContextJoin.lean) の gap と exactTable。
2. 添字。旧側の一つの親に L と H を返す子がある。新側は二つの親にそれぞれ片方しかない。子を親ごと包んでから別々に移すことは可能でも、先に親の行き先を決めると移せない。[ExchangeContextFibres.lean](ExchangeContextFibres.lean) の gap は依存を忘れた Exchange が実際に真であることも示す。
3. 資源。同じ値を返す実装でも、旧側が一回専用で新側が複製を許すと、変換コストゼロで同じスロットを直接渡す契約は破れる。独立の資源を新たに作る変換まで排除する主張ではない。
4. 複合。旧・新とも親 false は常に偽、true は鍵の否定を返す。旧側は両親とも一回専用。新側で false だけが再利用可能になった。直接渡せる新しい親は true のみ。旧 false のためには鍵 false を true に、旧 true のためには同じ鍵を false に移す必要がある。[ExchangeContextMixed.lean](ExchangeContextMixed.lean) の jointGap。
5. 無限。自然数の順序を逆順へ移す。各有限区間なら x を n−x に写せるが、全体を移すと自然数の無限降下になる。[ExchangeContextBoundary.lean](ExchangeContextBoundary.lean) の infinite。個々のクライアントは有限でも、クライアントごとに別々の写像を選ぶと弱すぎる。

## UK-H67 からの導出

[ExchangeContextLocal.lean](ExchangeContextLocal.lean) の Schema はソート、各ソートで見える結果、任意の有限個の引数を取る局所操作からなる。Model はその解釈。任意の入力環境 a,b を固定し、対応する値の組を次の二規則で作る。

- 同じ変数から得る旧値と新値を入れる。
- 同じ操作の各引数に既に入った組を渡し、両側の結果の組を入れる。定数は引数ゼロである。

この作用は単調であり [UK-H67 の Least](PrinciplesClosurePrinciple.lean) をそのまま使える。generate と witness により、生成された組と共通の有限クライアントが作れる組は一致する。判断器を定義中に参照しない。

| 定理 | 結論 |
|---|---|
| leastTest, local_iff | 観測を保存する閉じた関係の存在、最小閉包上の全組の観測一致、全クライアントへの応答の一致は同値 |
| universal, every | 型ごとに一つの移行写像を選べることと、任意の変数族について旧環境の応答像が新環境の応答像に含まれることが同値 |
| reuse, compose | 一度選んだ移行を任意の環境に適用でき、移行を合成できる |
| [Bridge.recovers](ExchangeContextBridge.lean) | begin と step を零・一引数操作にすると UK-H68 の四つの義務と一致し、開始対の一致と状態の観測商の包含が戻る |
| [unary](ExchangeContextBoundary.lean), Join.noLargest | 零・一引数では安全な関係が存在するなら最大のものがある。二引数では入力が空でも、左だけと右だけの二つの安全な関係が共通の安全な上界を持たない場合がある |

逆向きの鍵は、旧値の全てを別々の変数とし、その値自身を割り当てる一つの環境を使うこと。新側の一つの環境が全入力に共通の移行関数になる。無限個の変数を許す。有限クライアント一つが無限の入力を読むわけではない。

## 依存と資源を保つ文脈

[ExchangeContextRegulated.lean](ExchangeContextRegulated.lean) では、親への射影を含む文脈間の写像を指定する。Legal は射影と移行が可換で、新側が許す需要が旧側でも許されること。これらは観測一致を使わずに判定する。恒等と合成で閉じる。
固定した文脈 T から各世界に入る合法な環境を、全クライアントへの応答が等しいとき同一視する。faithful は商を応答で忠実に表せることを示す。transfer は次の同値を示す。

    A から B に移行できる
    ⇔ 全ての T について Image(T,A) ⊆ Image(T,B)

右から左には T=A の恒等環境を使う。型や予算に関する情報は T と合法性に残る。無条件の出力集合からそれらを推論できたという意味ではない。

Fibres.nested では「全ての親 x に対し、ある親 y があり、x の全ての子に y の中で対応する子がある」に帰着する。Mixed.exactMixed はさらに次の順序を導く。

    ある共通の鍵写像 g が存在する。
      全ての旧親 x に対して新親 y を選び、新側の需要を旧側で許せる。
        全ての子 p : Child(x) に、子 q : Child(y) を選べる。
          全ての鍵 k で see(x,p,k) = see'(y,q,g(k))。

Resources.legalClients は一つの自由変数について需要をソートに載せ、引数の使用量を加算したとき、Fits を満たすクライアントだけを観測する構成。入力には正しい需要を付ける必要がある。係数は単位、分岐の合流や捕捉判定は対象外。Mixed の親別モードは数学模型であり、現行 Surface の新しい構文ではない。

## 実験と限界

| 試験 | 結果 |
|---|---|
| [cli.py](scripts/exchange-context/cli.py) | 二抽象型の生成義務を確認。XOR 同士の恒等移行は exchangeable。XOR → OR は unfinished。添字付き Part は、親の行き先の上に移す関数 `movePart(index b: Base, s: Part(b)): Part@2(moveBase(b))` を求める。once の直線・分岐各三例を確認 |
| [search.py](scripts/exchange-context/search.py), [ExchangeContextScan.lean](ExchangeContextScan.lean) | 二値表256組で平坦な包含226、親別に子を選べるもの202、二つの共通写像を選べるもの114。4,096候補の局所閉包と固定写像の直接照合が一致。存在判定を Python とも照合 |
| [mixed.py](scripts/exchange-context/mixed.py) | 二親、二鍵、子の応答行の非空部分集合で50,625組。親別に鍵写像がある21,558組のうち共通写像あり18,112組。これらに親別の二モードを振った289,792件中196,020件が移行可能。親別には合法でも共通鍵写像がないもの7,548件 |

[ExchangeContextFinite.lean](ExchangeContextFinite.lean) は未導出の事実をリストに置き、前提が揃った事実を消す。各回で真に短くなるか停止する。compiled は規則表が Layer と一致し、観測検査が正確なら完全判定になることを示す。任意の Spec からその表を作るコンパイラは含まない。CLI の unfinished は不可能性の証拠には使っていない。

## yuta 全体にどう使うか

- 核にとって必要な判断と、探索や正規化を速くするための規則を分ける。UK-H67 の redundant で近道が追加の事実を作らない条件を検査できる。
- [ExchangeContextReplay.lean](ExchangeContextReplay.lean) の exactCache は、肯定的な判断を初期事実として足しても結論が変わらない必要十分条件を与える。保存した各事実が現在の規則から導けること。retained は新旧に共通の規則だけを使った導出なら両側で再利用できると示す。kernel は現行 TermOK に接続する。循環する保存済み事実どうしの参照だけでは不十分。失敗のキャッシュや依存抽出の実装は含まない。
- Surface では穴の候補と成立の根拠を区別する。compare の法則関係、exchange の一様な移行、実行時の資源保存は別々の問いとして扱う。
- 機械の停止、全構文の意味保存、任意の依存除去、高階値、部分計算、Lean 上の選択関数の yuta での表現可能性は、今回の定理から自動的には従わない。

## 再現

archive/UK-H69 のルートで実行する。

```sh
lake build yuta Tests.SpecBoundary research.ExchangeContextTests research.ExchangeContextScan
for f in research/ExchangeContext*.lean; do lake env lean -DwarningAsError=true "$f" || exit 1; done
python3 research/scripts/exchange-context/cli.py
python3 research/scripts/exchange-context/search.py
python3 research/scripts/exchange-context/mixed.py
python3 Tests/layers.py
```
