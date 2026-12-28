| 判定対象 | 結果 | 受理の変化と範囲 |
|---|---|---|
| E4　事実の輪と燃料 | **修正済み** | `settleAt` と `openedAt` の64回の上限を撤去。前回版が断った `Fuel.yuta` を受理し、核の答えは `Z`。二分木版も最後まで照合して `Z` |
| 採用した形 | **順序付きの置換列** | 新しい事実が左辺に触れる所から列を組み直す。使うときは列の長さ、同じ段の反復では項の節数が下がる |
| 既存の受理 | 指定試験で後退なし | `one.py`、`one_limits.py`、`OneReread`、`SourceGaps`、`source-meaning` は成功。`Examples/` は95ファイルを含む56組で前回版との差0 |
| 核と照合の一致 | 1,792通りで一致 | 閉じた呼び出しを核で検査・計算してから照合。任意の核の項に対する完全性は未証明 |
| E3　意味が違う本体 | 21組すべて拒否 | `LanguageEquationSwap.lean` の核の計算で区別できる組。候補を壊した試験でも誤受理なし |
| E3　真の事実 | 5定理を再検査 | 新しい `solveIff` で置換列を満たす解釈が前後で等しいことも証明 |
| E5　方向 | 6組とも両コマンド成功 | 直接の `match`、前向きの `rewrite`、逆向きの `rewrite` の異なる2版を順序付きで比較 |
| 二分木の節数 | 自己参照では増殖なし | 別の、輪のない倍化列は保存が線形、展開結果が指数。main の展開結果と一致 |

## 何が止まるようになったか

前回の `a39ad67` では `e : f(a) == S(f(f(Z)))` を開いてから `a` の `Z` の場合に入ると、古い対の左辺が `f(Z)` になる。右辺の中にも `f(Z)` があり、置換と計算を繰り返すたびに項が大きくなった。64回で断っていた。実際には `flip(Z) = S(Z)`、`flip(S(k)) = Z` なので、この場合は `test(flip,Z,refl)` で起こる。

今回は `Case.facts` を順序付きの置換の合成として使う。型は従来の対のリストを維持した。核・翻訳、手がかりを読む規則、`Reads` は変更していない。

1. `learn x y` は左辺に `x` が現れない先頭部分を維持する。残りの先頭に新しい式を置き、`solve` で順に処理する。毎回、すでに決めた列を両辺に作用させる。一致すれば消し、片側に相手を含むときは含む側から縮める。同じ左辺が重なると、先に決めた値と後の値との式が残る。例えば `a → b, b → c` の後で `c = a` を処理すると `c = c` になる。処理待ちの式は毎回1個減る。以前の対の向きを点検する追加の反復はない。
2. `replay` は最後の段を除いた列で先に項を整え、最後の段が効いた場合に計算し、同じ短い列で計算結果も整える。どちらの再帰呼び出しでもリストは短くなる。1段の `applyFact` で同じ置換を続けるのは、置換後の節数が厳密に小さくなったときだけ。例えば `S(k) → k` は `S(S(k))` に2回使える。向きの選び方や、入力の列が無矛盾かどうかに停止証明は依存しない。
3. 名前での比較は、大域名から始まる対だけを1回畳み込む。そこで決まらなければ、両方の元の項から通常の比較を行う。名前での比較が行った一部の置換を通常比較の前に重ねない。

この停止性は事実の処理についてのもの。既存の核の `compute`、構文の深さ、`everywhere` や手がかりの分岐の深さに関する別の上限は残る。一般の実行時間の多項式上界も主張しない。`replay` は1段につき短い列を最大2回たどる。

### 形の選択

- 単に学んだ順で1回ずつ使う案も実装して試した。後の計算から現れた `f(Z)` に前の事実が使えない場合があった。左辺の影響箇所から組み直しても、最後の段の後に短い列を使わない試作では、乱数の種12345、各10組と固定枠各3組で416通り中30通りの正しい本体を断った。
- 新しい式を常に先頭に置いて全体を解き直す試作は、輪のない二分木の列でも保存中に木を展開した。14段で左右辺の合計65,532節。左辺に影響のない先頭部分を維持すると56節で済む。
- 節数だけで全ての式の向きを決めると、未知の値を構成子の形で開く `a → S(k)` まで逆向きになる。同じ大きさの名前にも別の順序が要る。今回、節数は1段内の再帰にだけ使う。
- 部分項に番号を付ける合同閉包なら、同値類と共有を明示できる。一方、束縛子の下の持ち上げ、核の計算で新たに現れる部分項、開いた構成子の形の復元まで扱う必要がある。今回は既存の `replaceSame`、`factsSame` を使える列で反例を解消できた。全ての合同な式が同じ代表になるという保証はない。

## 結果の確かめ方

### 後で引数が一致する例と二分木

`LanguageEquationFuel.lean` は翻訳済みの引数の型から `shapes` で `refl`、次に `Z` の枝に入る。共通の欄を `p` と書くと、二分木版の置換列は次の順になった。

```text
a                    → Z
f(Z)                 → p
F(f(p), f(p))        → p
e                    → refl
```

`f(a)`、`f(Z)`、`F(f(f(Z)),f(f(Z)))` はいずれも1節の `p` に落ち、もう一度整えても変わらない。自己参照を含む情報を残したまま、前回の `5 × 2^n − 3` 節への増殖を止めた。単項の版で先に `a` を開いた場合も受理した。直接与えた自己参照、`k = S(k)` による128回の縮約、`f(x) = y, f(Z) = S(Z), x = Z` からの3項の一致と `y = Z` の矛盾も検査した。

`origin/main` の `0f47e5f` は等式の `match` を受け付けない。このため main の実行ファイルでこの原文を通したという比較はできない。`Fuel.mainSettle` に同版の `settleAt` を移し、同じ添字と `Z` の枝の式を main の追加順で与えた。二分木版の上の3項は順に7、2、7節。main では `a = Z` が古いキーに及ばず、`f(a)` と `f(Z)` は異なる項のまま残る。

別に、輪のない `xᵢ = F(xᵢ₊₁,xᵢ₊₁)` を `n` 個与えた。この順序で保存した両辺は合計 `4n` 節だが、`x₀` を木として全部書くと各段で子を2個ずつ出力するので `2^(n+1) − 1` 節になる。main との項の一致を毎回検査した。表の節数は前回と同じく適用を1節とし、関数名を別に数えない。メモリ上の共有を数えた値ではない。時間は `lake env lean --run` での1回の測定で、新版の `agree` 列と `settle x₀` の合計。翻訳・節数の計数・main の再現を除く。

| 子の数 | 式の数 | 保存した両辺 | 結果の深さ | 結果の節数（新版と main 共通） | 新版 μs |
|---:|---:|---:|---:|---:|---:|
| 1 | 16 | 48 | 17 | 17 | 4,611 |
| 1 | 32 | 96 | 33 | 33 | 24,339 |
| 1 | 64 | 192 | 65 | 65 | 155,702 |
| 2 | 4 | 16 | 5 | 31 | 943 |
| 2 | 8 | 32 | 9 | 511 | 9,041 |
| 2 | 12 | 48 | 13 | 8,191 | 262,004 |
| 2 | 14 | 56 | 15 | 32,767 | 1,396,832 |

### 等式を開く順序

`LanguageEquationOrders.lean` は `a = b = Z, c = S(Z), f = flip` を共通の証人にした。まず値を選び、その値を返す変数・構成子・呼び出しを深さ3まで組み合わせて両辺を別々に生成した。各個数につき、無作為の組に加えて次の3枠を設けた。

- `f(a) == S(f(f(Z)))` と `a == Z`。引数の一致が後から分かる順も必ず含む。
- `a == f(c)` と `c == f(a)`。最初の2枠の余った仮定は無作為。
- `f(a) == S(b), f(b) == c, a == b, b == Z` の先頭から必要な個数。途中でキーが重なる。

仮定の宣言順を固定し、各組で `match` 順の全順列を重複なく列挙した。通常版は式をそのまま返し、枝あり版はさらに `match 式 { Z => c; S(t) => t; }` を置いた。通常版は種98117で各40組と3枠、枝あり版は種12345で各10組と3枠。穴のない `Surface.build` と `World.run "M.run" []` が成功した後、同じ束を `Reread.everything` に渡した。翻訳できない場合も試験を失敗させる。

| 仮定 | 順列 | 通常版 | 枝あり版 | 核で実行成功 | 照合で受理 |
|---:|---:|---:|---:|---:|---:|
| 2 | 2 | 86 | 26 | 112 | 112 |
| 3 | 6 | 258 | 78 | 336 | 336 |
| 4 | 24 | 1,032 | 312 | 1,344 | 1,344 |
| 計 | | 1,376 | 416 | 1,792 | 1,792 |

枝あり版では試作が13通りを拒否した。例えば `e : S(f(c)) == c` から `match e { refl => match S(f(c)) { Z => c; S(t) => t; }; }` に進む場合、`c = Z` なら `S(f(Z)) = Z` が矛盾し、`c = S(t)` なら `f(S(t)) = t` が必要になる。そこで `solve` 中に構成子が現れたら、通常は構成子が結果になる向きを選び、同じ族・番号・欄数なら `rules` と `fieldRules` で欄の式に分けた。両者の再帰は構文の大きさが減る。異なる番号が残れば `learn` がその場合だけを `.impossible` とする。これで同じ値を開き直して256段の上限に達した例も解消した。上限そのものは変更していない。

### 真の事実と差し替え

- `Agreement.lean` の `applyFactSame`、`replaySame`、`settleAtSame` は、真の事実の下で成功した置換・計算が意味を保つことを示す。`Live.lean` には同じ再帰に沿って名前の範囲の保存を示す補題を置いた。
- `LanguageEquationStep.lean` の `solveIff` は閉じた任意の解釈 θ について `Holds θ (solve fs todo) ↔ Holds θ fs ∧ Holds θ todo`。向きの選択と構成子の分解を含み、元の制約と解釈の集合が等しい。特に、自分を含む事実を捨てていない。`consistent` は真の列に番号の衝突がないことを示す。`learned` から `agrees`、`rowSafe` に渡るので、実在する行が新しい矛盾判定で落ちることはない。
- `reflReal`、`chooseRefl`、`oneStep`、`comparedAt`、`hintLeaf` と `solveIff` の公理の依存は全て `propext`、`Classical.choice`、`Quot.sound` のみ。手がかりの正しさを仮定しない。前回と同様、行の解釈を与える `Real` や子の帰納仮定が必要な局所定理で、`Program.right` 全体の証明ではない。
- `LanguageEquationSwap.lean` は変更していない。核で値が異なる21組、λ の手がかり8通りで取り違えをすべて拒否。21組には `a = b, b = c, c = a` の全6順、呼び出しを介する輪の両順、同じ左辺に合流する例の両順を含む。値が同じ対照5組のうち `rewrite` の向きだけが違う核の本体の差し替え1組は、従来どおり照合が拒否する。両方の原文を各自の翻訳と照合するとそれぞれ受理する。

### 回帰試験と E5

`Tests/one_limits.py` に前回の反例、二分木版、上記の `S(f(c)) == c` の3件を実行結果付きで追加した。

| 試験 | 結果 |
|---|---|
| `lake build yuta one-link source-meaning` と `Agreement`、`Live`、`Values` | 成功 |
| `one.py`、`one_limits.py`、`SourceGaps` | 成功 |
| `OneReread` | 21組、検出1,727、影響なし42、見逃し0 |
| `source-meaning 1500` | 既存例1,680呼び出し・法則609例、スキップ18。生成1,500件の114,110呼び出し・等式451件、lex 1,500件の30,016呼び出しで差0 |
| `source-meaning holes 800` | 800件の130,964呼び出しで差0 |
| `HintBench.py` | 変更前の `a39ad67` の実行ファイルと終了値・標準出力・標準エラーを比較。56組で差0。未完成の `Format/Draft` は両方で拒否 |

`directions.py` は `e : S(a) == S(b)` から `a == b` を直接 `match` で示す版、`match` で得た `h` を `rewrite h`、`rewrite <- h` で使う版を作る。`--compare` では Spec の法則の証明を変え、`--exchange` では実装側でも `(N, a == b)` を返す補助関数の本体を変えた。その先頭の値を返す `get` の交換を検査した。全6順でそれぞれ `equivalent`、`exchangeable`。廃止した構文は読み込ませていない。これは現行構文での向きの検査であり、旧版との任意の移植に対する結論ではない。

### 再現

リポジトリ直下で順番に実行する。`limit.py` の第1引数は秒、第2引数は MiB。子プロセスを含むプロセスグループの RSS を約50ミリ秒ごとに調べ、時間かメモリの上限を越えたら終了する。サンプリングの間の瞬間的な最大値は保証しない。Examples の比較には変更前に保存した `a39ad67` の実行ファイルを `OLD` に指定する。

```sh
export LEAN_NUM_THREADS=2
run_limited() { python3 research/scripts/language-equation/limit.py "$@"; }
run_limited 180 4800 lake build Yuta.Surface.Agreement Yuta.Surface.Live Yuta.Surface.Values
run_limited 240 5500 lake build yuta one-link source-meaning
run_limited 20 2600 .lake/build/bin/yuta research/scripts/language-equation/Fuel.yuta --run run
run_limited 120 4000 lake env lean --run research/LanguageEquationFuel.lean
run_limited 120 4000 lake env lean --run research/LanguageEquationSwap.lean
run_limited 120 4000 lake env lean research/LanguageEquationStep.lean
run_limited 240 3900 lake env lean --run research/LanguageEquationOrders.lean 40 98117
run_limited 200 3900 lake env lean --run research/LanguageEquationOrders.lean 10 12345 branch
run_limited 60 2800 python3 research/scripts/language-equation/directions.py
run_limited 300 4500 python3 Tests/one.py
run_limited 180 3800 python3 Tests/one_limits.py
run_limited 300 4500 lake env lean --run Tests/OneReread.lean
run_limited 180 4200 lake env lean --run Tests/SourceGaps.lean
run_limited 360 4500 .lake/build/bin/source-meaning 1500
run_limited 260 4500 .lake/build/bin/source-meaning holes 800
run_limited 400 4500 python3 research/scripts/meaning-reread/HintBench.py "$OLD" .lake/build/bin/yuta
```

## 帰納法の差し替え見積り

`Program.right` までの既存の帰納法の移行は別作業のまま。今回済ませた `Agreement`、`Live` の局所補題と `LanguageEquationStep.lean` の原型は、以下の残り行数に二重に含めない。

| 対象 | 残る差し替え | Lean の概算 |
|---|---|---:|
| 名前と呼び出し | 旧2語に関する特別な場合の除去 | 15〜30行 |
| 事実の保存 | `runLearn` と `Good.learn` に `updateFacts`、`solveIff`、`consistent` を接続。`Made.learn` に `rules`、`fieldRules`、`solve` が名前の範囲を保つ補題を追加。`Beside`、`Steady.learn` は成功した場合の状態から得る | 100〜155行 |
| 被覆 | `agreeGood` と添字列の帰納で、真の入力なら `.impossible` にならないことを `agrees`、`rowSafe` の形で渡す。`shapesCover` の組・族と `shapesSatisfy`、`Steady.shapeOf` に反映 | 90〜145行 |
| パターンと意味 | `refl` の空束縛、`chooseRefl`、構成子の印の排他性 | 45〜80行 |
| 読みの帰納 | `bindPat`、腕の尽きた場合、型と λ 内の被覆を既存の比較に接続 | 60〜100行 |

合計 **310〜510行**。前回の250〜420行から60〜90行増と見積もる。増える理由は、置換列を組み直す際の各欄の名前の範囲と、後から見つかる衝突の扱い。従来の `agreeSays`、`agreesSays` は無条件で `.impossible` を否定していた。現在の `learn` は矛盾した入力で実際にこの結果を返すので、そのままでは使えない。真の式と解釈を前提とする保存・被覆の補題にまとめられる。旧場合の削除量はこの概算の外とした。
