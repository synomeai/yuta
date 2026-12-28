| 対象 | 判定 | 根拠と範囲 |
|---|---|---|
| 統合 | 指定ビルド・3試験とも成功 | `Reread.lean` の衝突6か所を解消。手がかりの規則は維持。git の索引は未変更 |
| E1 | 試した範囲で成立 | 指定試験と差し替え用の両版で核検査を通した。一般の型付けは未証明 |
| E2 | 到達可能な場合の脱落は見つからず | 到達可能な空の枝を含む原文3件を照合で拒否。矛盾する枝の後の生きた枝も検査した |
| E3 | **意味が変わる誤受理は見つからず** | 核の結果が異なる21組をすべて拒否。λ の本体を差し替えた1組も手がかり8通りで拒否。`LanguageEquationStep.lean` で任意の H について条件付きの1歩を証明 |
| E4 | **反例あり** | 核で `Z` を返すプログラムを `settleAt` の64回で拒否。別の例では1回ごとに書き換え対象が倍増。実装上の無限実行は確認していない |
| E5 | 今回は未判定 | 旧構文との `--compare`、`--exchange` の再試験はしていない。下記の向きの試験は別の入口 |
| E6 | 全称は未判定 | 移行済みの例と指定試験は成功。旧構文は復活させていない |
| 証明全体 | 未完 | `lake build Yuta` で直接止まるのは3ファイル。`Program.right` は未証明 |

## 反例と再現

以下はリポジトリ直下から順に実行する。Lean の起動は直列、各実行は `LEAN_NUM_THREADS=2`。

### E4　後で引数が一致すると古い事実が自分を含む

最小化した本体は次の `test`。末尾の2宣言は呼べる入力の証人で、削っても照合時の拒否は起きる。

```yuta
Library M {
  data N { Z; S(N); }
  fn test(f: N -> N, a: N, e: f(a) == S(f(f(Z)))): N {
    match e { refl => match a { Z => Z; S(k) => Z; }; }
  }
  fn flip(n: N): N { match n { Z => S(Z); S(k) => Z; } }
  fn run(): N { test(flip, Z, refl) }
}
```

```sh
export LEAN_NUM_THREADS=2
lake build yuta one-link source-meaning
.lake/build/bin/yuta research/scripts/language-equation/Fuel.yuta
# ここだけ終了値 1 を期待
lake env lean --run research/LanguageEquationFuel.lean
```

`Surface.build` が成功し、`World.run "M.run" []` は核の検査・計算を経て `Z` を返す。`flip(Z) = S(Z)`、`flip(flip(Z)) = Z` なので引数の `refl` は実在する。`Reread.everything` は `the equations of a case do not settle` で拒否する。先に `a` を開き、各枝で `e` を開く版は照合に成功し、核の答えも `Z`。

1. `e` を開くと、共通の欄を経て `f(a) → S(f(f(Z)))` を得る。右辺に `f(a)` は現れない。
2. `a` の `Z` の枝で `learn` は古い事実の両辺も書き換える。結果は **`f(Z) → S(f(f(Z)))`**。向きを調べるのは追加する事実だけで、更新した古い対は調べ直さない。
3. 再読時に等式の型を整えると、内側の `f(Z)` がまた対象になる。未知の `f` は核の計算で消えない。`f(Z)` から始めると深さは `2 + 2n`。64回で130、燃料128でも同じ失敗を確認した。上限を増やすだけでは解決しない。

この反例は研究用に残し、照合の向きや燃料の変更は行っていない。修正を検討するなら、古い対を更新した後にも包含関係を調べる必要がある。これだけで複数の対や計算をまたぐ停止性まで示せるかは未確認。

### E4　二分木と事実数

`LanguageEquationFuel.lean` の後半は `S` を二分木の構成子 `F` に替え、`e : f(a) == F(f(f(Z)), f(f(Z)))` とする。`flip(Z) = F(Z,Z)`、`flip(F(l,r)) = Z` とすれば、これも核で `run() = Z`。検査済みの宣言から型を取り、実際の `shapes` で `refl` と `Z` の枝を順に開いた。

`f(Z)` の出現数は1回で2倍になる。構成子・変数・関数適用を各1節と数え、適用の関数名は別に数えない。木としての大きさは `5 × 2^n − 3`、深さは `2n + 2`。1、2、4、8、10回で7、17、77、1,277、5,117節を確認した。メモリ上の共有量を測った値ではない。急増するので二分木の版は10回までとし、64回の照合全体は走らせていない。

次は輪がない場合の切り分け。`agree` に `xᵢ = S(xᵢ₊₁)` または `xᵢ = F(xᵢ₊₁,xᵢ₊₁)` を順に与えて `settle x₀` までを測った。人工の項で、翻訳・入出力・節数の計数を除く。`lake env lean --run research/LanguageEquationFuel.lean` を3回実行した中央値。時間はこの環境での目安。

| 子の数 | 事実数 | 深さ | 節数 | 時間 μs |
|---:|---:|---:|---:|---:|
|1|4|5|5|295|
|1|8|9|9|343|
|1|16|17|17|1,164|
|1|32|33|33|5,352|
|1|64|65|65|28,875|
|2|4|5|31|365|
|2|6|7|127|1,349|
|2|8|9|511|6,103|
|2|10|11|2,047|28,647|
|2|12|13|8,191|163,576|
|2|14|15|32,767|686,289|

`k == S(k)` と `a == S(b), b == S(a)` の両順では燃料切れなし。有限の自然数では呼べないため、これらの本体変更は E3 の件数から外した。`a == f(b), b == g(a)` は両順を通し、`f = g = id` で結果も調べた。単に輪があることと、後の学習で向きが壊れることを分けて観察した。

### E3　接続の束の差し替え

```sh
lake env lean --run research/LanguageEquationSwap.lean
lake build Yuta.Surface.Agreement Yuta.Surface.Values
lake env lean research/LanguageEquationStep.lean
```

`LanguageEquationSwap.lean` は同じ型の2版を別々に構築し、一方の `Built.world.defs` の `M.test` だけを他方の核の項に差し替える。両方の閉じた適用を元の環境の `Kernel.accepts` で検査し、`UK2.compute` の結果を比べる。差し替え後の `World.run` は元の宣言を参照するため、この判定には使わない。照合は `everything` または `everythingWith` で行う。

| 試験 | 結果 |
|---|---|
| `S(a) == S(b)` の後の左右、片枝だけの変更 | 原文の `a` と `b` が同じ項になる対照に加え、直接 `a`、直接 `b` を返す異なる項も試した。等しい入力で同じ値となり受理。`S(b)` や片枝の `S(k) → k` は拒否 |
| `rewrite e` と `rewrite <- e` | 別の等式を開いた後、目標 `(N,a == b)` で向きだけを逆にすると、両方 `(Z,refl)` だが差し替えは拒否。各版単独では通る。値も変えた版は拒否 |
| 事実の順序と重複 | `a=b,a=c`、相互に参照する呼び出し、`f(a)=S(u), f(b)=S(v)` の後に `a=b` で左辺が重なる場合を各2順。`a=b,b=c,c=a` は全6順。異なる結果をすべて検出 |
| 空の `match` | `e:a==Z` で先頭の `S(k)` 枝は矛盾。そこだけを変更すると受理し、続く `Z` 枝を変えると拒否。別途、構築を通さず到達可能な場合を欠く原文3件を `compare` に渡し、全件拒否 |
| 添字・等式・関数・資源 | 等式で添字付けた `W(e)`、その値同士の等式、等式の証明同士の等式、関数同士の等式、資源 `R` の等式で両方の資源を戻し付随する値を変えた場合も検出 |
| 型同士の等式 | `A == B`、`N == N` は構成子名として解決を試みて失敗。`(Z == Z) == (Z == Z)` は型を値にできず失敗。別途 `eqFamily (.univ 0)` と人工の局所 `e:B==B` では `Z` を受理、`S(Z)` を拒否。ただし核もこの `refl` を受理せず、正しい入力の試験には数えない |
| λ の手がかり | `fn(e) { match e { refl => a; } }` を `c` に差し替え、`a=b=Z,c=S(Z)` で確認。元の本体では正しい候補、誤候補の後に正しい候補の2通りだけ成功。空、別の宣言、等式の逆向き、捕捉の逆順、範囲外の深さ、別の本体は拒否。変更した本体は全8通りで拒否 |

以上の通常の26組のうち、結果が異なる21組は全件拒否。同じ結果の対照5組は4組受理、向きだけの1組拒否。有限の試験は一般の意味保存を保証しない。

### E3 の1歩で証明したこと

`LanguageEquationStep.lean` は `Agreement` と `Values` を取り込み、未移行の証明には依存しない。

- `rewriteFacts`、`learned` は向きを反転しても、旧事実の両辺を書き換えても `Fits` が保たれることを `replaceSame` と対称律・推移律で示す。`agrees`、`rowSafe` は真の添字と構成子に対して、全体を拒否するか、真の事実を持つ枝を返す。`.impossible` でその枝だけを捨てる経路はない。
- `oneStep` は任意の `H : Hints` で、`sameBody H` が等式を開く要求を出し `everywhere` が成功したなら、実在する0番の行が真の事実の下で `Covered` となることを示す。次の分岐があってもここまで成立する。
- `comparedAt` はその子がデータ型の葉に到達し、子で読み取った値が原文の値 `w` を表すという帰納仮定から、比較先の核の項についても `At s M all K w (θ.act u) (θ.act a)` を導く。`hintLeaf` は任意の候補の適用と葉の値の `Agree` を示す。`chooseRefl` は等式の族に通常の構成子の印がないときの `Meaning.choose` を扱う。
- 前提 `Real` は、解釈 θ が新しい欄まで割り当てられ、その構成子と添字が実際の値に合うこと。`reflReal` は添字のない台で共通の欄からこれを作る。一般の型付き入力からの θ の拡張、子の帰納仮定、関数を返す場合の外延的比較、入口からの接続は残る。手がかりの出所や正しさは仮定していない。
- `#print axioms` で確認した5定理の依存は `propext`、`Classical.choice`、`Quot.sound` のみ。

## 統合と検査

等式には通常の `World.instOf` の登録がない。`shapes` は核の等式族の行を全て選び、通常の族と同じ `shapeOf → partsOf → agree → learn` を使う。`bindPat` は原文の `refl` に引数がなく、核の欄が原文の束縛にならないことだけを別扱いする。腕が尽きても、未知なら開き、構成子の値が残れば拒否する。空の行集合または添字の矛盾で初めて比較対象がなくなる。

候補表の検索は `Hints.checked` のみ。直接読める λ の規則を維持し、候補が必要な所で候補がなければ拒否する。候補は型と全葉を検査し、失敗時に旧方式へは戻らない。`Reads` と既存の証明ファイルは未変更。旧2語は通常の関数名として宣言・実行できることも確認した。

```sh
python3 Tests/one.py
python3 Tests/one_limits.py
lake env lean --run Tests/OneReread.lean
lake env lean --run Tests/SourceGaps.lean
.lake/build/bin/source-meaning 100
lake build Yuta
```

最後の全体ビルド以外は成功。`OneReread` は21組、検出1,727、影響なし42、見逃し0。`source-meaning` は既存例1,680呼び出し・法則609例、スキップ18。生成100件の7,620呼び出し・等式29件と lex 100件の2,016呼び出しで差0。

追加試験 `SourceGaps` は原文と核を別のファイル名で読んでいた。比較する原文側の候補を渡すようにし、原文の構築に失敗する試験では空表を渡した。従って不正な原文の一部は候補不足の段階で拒否される。`sameReply` は従来「区別しない」と期待した1件。手がかり版では `W` に格納された関数の違いが残る。両版単独の成功と、入れ替えた時に `say` の本体比較で拒否することを個別に検査した。

### 通らない証明の一覧

| 直接の停止位置 | 内容 |
|---|---|
| `Structural.lean:205` | `patSized` の `.proof` に対する `refl` 成功が未処理 |
| `Judgement.lean:91,99` 各2件、`:143,147` | `Ordinary.name`、`Constructor.call` の未定義の `special` と後続の規則 |
| `Cases.lean:296,298` 各2件、`:428,469,600,619` | `agreeGood`、`runLearn`、`shapesCover`、`Steady.shapeOf`、`shapesSatisfy` が旧状態更新・旧分岐を仮定 |

次の37モジュールは上記に直接・間接に依存し、今回の全体ビルドでは個別の成否を判定できない。特に `Halts.haltCall` と `Spoken.speakCall` に `special` が残る。`Typing` は手がかりの枝だけでも未移行だった。

- Equality、Halts、Meets、Preservation、Branch、Certify、Extraction、HintScope、Inputs、Paths、ReadPatterns、Says
- Capture、Compared、Declarations、Facts、FromRuns、Here、HintReads、HintSound、CertifiedReading、Coverage、HintCover、Keeps、LambdaVisit、Parts、Programs、Speaks、Tables
- Certificate、Looks、Speech、Calls、Spoken、Checked、Reads、Typing

## 4　次の区切りでの帰納法の差し替え見積り

`PROOF14.md` の `VisitsRead` から `Program.right` を目指す経路で、今回の変更に由来する分だけを見積もる。行数は新規または書き直す Lean の概算。既存の待ち表の撤去、入力の型付け全体、E4 の修正は含めない。

| 対象 | 差し替える内容 | 新規・書き直し |
|---|---|---:|
| 名前と呼び出し | `absurd` の矛盾導出、`inject` の拒否、両方の `special = false` を外し、普通の局所・宣言・構成子に合流。`running` に `readable` の除外なし | 15〜30行 |
| 事実の保存 | `runLearn`、`Made.learn`、`Good.learn` を反転・両辺の置換・追加に合わせる。`replaceIn` で範囲、`replaceSame` で真実性、`Beside` で番号と環境。`agreeGood` の末尾を共有 | 65〜100行 |
| 被覆 | `Known.equal` から非隠蔽と単一行を得る。通常の行と共通の `partsGood`、`agreeGood` に渡し、主語の再 `settle` を挟む。`shapesCover`、`shapesSatisfy`、`Steady.shapeOf` を更新 | 65〜110行 |
| パターンと原文の意味 | `Pattern.refl` または同等の `MatchAt`、`chooseRefl`、`patSized` の空束縛。等式の印と通常の構成子の印が排他的であることを `marksOf`、各部品の `Marked.data` から渡す | 45〜80行 |
| 読みの帰納 | `bindPat` の `refl` 成功と `TypedRequest`、`armsOf []` の要求と既知値の拒否、型内・λ 内の被覆。`Reads.split`、`Reads.impossible` と既存の葉比較を再利用 | 60〜100行 |

合計 **250〜420行**。旧分岐の削除は別に約80〜130行。既存の証明を差し替える作業は増える。旧 `inject` は照合で拒否していたため、成功する場合の証明がなかった。旧 `absurd` はその場で構成子番号の相違を使えた。新規則では、起こる `refl` を落とさず、従来の全事実を更新した後も同じ解釈が成り立ち、再読が子に届くことまで必要になる。

`Typing.emptyType` の腕なし専用の使用、`Says.absurd` の旧呼び出し、`haltCall` と `speakCall` の特殊名の排除は消せる。`eqSays` は `rewrite` でも使う。`.never` を扱う一般の補題は停止の型を残す限り一括削除しない。`LanguageEquationStep.lean` は差し替えの参考で、上表へ別途加算しない。
