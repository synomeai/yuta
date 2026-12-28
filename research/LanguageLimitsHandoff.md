# 残っている不要な制限: Codex への引き継ぎ

2026-12-27。sanami さんの提案で、この作業の残りを Codex に渡す。この文書だけで続けられるように書いた。

## 1. 枝と束

束: `/mnt/project-files/limits/2026-12-27/limits-4.bundle`(main 75d43d72 を持つリポジトリで取り込める)。

| 枝 | 先端 | 土台 | 状態 |
|---|---|---|---|
| `exp/limits-4` | 74027639 | main 75d43d72 を取り込み済み(取り込みの前は 132dea12、土台は d309fa6) | 途中。今の main との1件ずつの比較がまだ |
| `exp/equation-match-2` | dac1392f | `exp/limits-4` の 132dea12(今の main は未取り込み) | 参考。今の main には載せない(§6) |

`exp/limits-4` は `fix/limits-2`(3bc188de)と `fix/limits-3`(6ab09345)を含む。`exp/index-equations-2`(821b0ce1)と `exp/equation-match`(3a9f4473)は、この2つの枝に置き換わったので使わない。

`Yuta/Kernel`、`Reread.lean`、`Compile.lean` は、`exp/limits-4` では変えていない。`exp/equation-match-2` は `Reread.lean` を提案として変えている。

`exp/limits-4` のコミット(古い順、6ab09345 の後):

1. df87a66d `compare`: 両方の Spec にある名前の食い違いを全部のモジュールで先に探し、その後で片方だけの名前を答える(c1)。
2. 0820b26e 再帰の結果を関数で包んで待たせるのは、本体がそれを実際に使う時だけにした。主語の印だった自由変数 `.var 1000000` はこの判定から外した。`Task.changing` には、互いに呼び合う関数のための同じ印が残っている(r1、r1-deep、r1-once)。
3. 4baae1ba、cc4409bd 場合分けで分かった等式を文脈に持つ形(§2)とその試験。
4. 2b6d579e 型の数え上げを表で行う(t1)。
5. cc9cd49e 固定された添字の上の再帰(§3)。
6. 132dea12 等式を使った後の `rewrite` の誤りを、その後の目標で報告する。
7. 74027639 main 75d43d72 の取り込み。衝突の解決のほかに、次の変更を含む。
   - 先の行に覆われて届かない行にだけ再帰の呼び出しがある関数は、再帰のない `elim` にする(r1)。今の main は r1 を断る。d309fa6 が受理していたのは、最初の検査で断った後、診断のための読み直しがその行を穴に替えて通していたからと見ている(推測。確かめたのは、18574445 と d70066d7 が断り、cf7870c6 と d309fa6 が受理すること)。
   - 結果を待たせる形で変換し直す時、本体が必要とした別の関数は作り直さない。使用量は、呼び先を展開しない項で数える。どちらも、直す前は型引数の数について指数の時間がかかった。
   - `TRef` のハッシュは外側の3層だけを読む。

## 2. `match` の変換の1つの形

前の版(821b0ce1)は、枝の中で目標と仮定を、解いた等式で先に書き換えた。そのため関係のない `Z` まで書き換わり、main が受理するものを断った(u3、u5)。

今の形は、枝に入っても main と同じ所までしか書き換えない。それ以外に分かった等式は、証明と型の組として `Scope.given : List (Expr × Expr)` に置く。

- `check`: 1つの項(`Syn.single`)は、まず `given` なしで検査する。通ればその項をそのまま使う。通らない時だけ `refine` を呼ぶ。
- `refine`: `constraints … (all := true)` で等式を最後まで解く。解けた変数は、目標、依存する仮定、有効範囲の項で置き換える。解けずに残った等式は `rewrite` と同じに使う。向きは次で決める: 片方がもう片方を含めば、含む方を置き換える。片方だけが止まった呼び出しなら、呼び出しを置き換える。それ以外は左を右に置き換える。
- 止まる理由: 1つの項について、残った等式はそれぞれ1回だけ、並んだ順に使う。使った後の検査は `given := []` で行うので、もう一度は使わない。向きが大きい項から小さい項へ必ず下がるとは主張しない。
- `matrix`: 枝の `given` が矛盾すれば(構成子が違えば)、その枝を閉じる。これは、行がない時か、行の本体が通らなかった時にだけ試す。
- `bindGiven`: 等式に変数を付け、次の `match` がほかの仮定と同じに運べるようにする。
- `constraints` は2つの使い方がある。`all := false` は main と同じ解き方(動機の等式用)、`all := true` は全部解く。
- `rewrite` で書き換える所がない時は、まず main と同じ(警告を出して進む)を試し、それで本体が通らない時に `refine` の後でもう一度試す。

この形で「main が受理するものを断らない」と考える理由は、main と同じ検査を先に行い、`given` はその後でしか使わないこと。証明はない。`bindGiven` が作る変数は後の `match` の動機に入るので、項が main と同じとは限らない。

## 3. 固定された添字の上の再帰

`fn one(k: T0(0)): N { match k { A => Z; D(v, g) => S(one(g)); } }` のように、添字が値で固定された引数の上の再帰。`recurse` は、まず等式なしの動機で試し、断られた時だけ `recurseWith t asks` で添字の等式を動機に入れる: `Π (idx) (x : T0 idx). idx == 0 → R`。部分の結果を使うには同じ等式が部分の添字についても要り、それは `refine` で証明する。証明できない部分は、再帰に使えないものとして外す。`IndexedMatch.md` の `both` はこれで通る。

## 4. 確認

### 済み

| 内容 | 版 | 結果 |
|---|---|---|
| main d309fa6 との比較(`cmp.py`: one_limits の全プログラムと Examples、492個) | cc9cd49e の時点 | 新しく断るもの0件。d309fa6 だけが落ちるか断るものが20件あまり |
| 手元の例の束(約400例)を d309fa6 と比較 | 4baae1ba の時点 | 新しく断るもの0件。main が時間切れになる3束(g、g2、poly)は比べていない |
| Codex の例(`codex.py`) | 74027639 の直前 | t1 と t3-50 以外は §5 のとおり。t3-50 は直した後に単独で 0.03 秒 |
| one、one_limits | 74027639 | 通過 |
| diagnostics | 74027639 の直前(使用量の数え方を変える前) | 通過 |
| conflict、spec_parts、search | 取り込みの直後(r1 の直しの前) | 通過 |
| source-meaning 1000 | r1 の直しの最初の版 | 食い違い0件。その直しは後で書き換えた |
| `exp/equation-match-2`: one、one_limits、conflict、lex_search、diagnostics、spec_parts、search、source-meaning 1000 と holes 500 | dac1392f(one と one_limits)、その前の版(残り) | 通過、食い違い0件 |

### 走らせていない

- **今の main 75d43d72 との1件ずつの比較。main に入れる条件なので、最初に行う。**
- `compare`、`exchange` の答えを前の版と比べること。
- `lake build Yuta`(全部の証明)と `Research`。`exp/limits-4` では一度も走らせていない。
- one-parser、codegen、one-link long、OneLexer、OneReread、qualified、outside、long、tools、SourceGaps、OneGenerate、ecosystem、round-trip、layers。
- `typed-values-parts.yuta` と `typed-values-flat.yuta` を、新しい形で通すこと。

## 5. まだ通らない例

| 例 | 今の答え | 見立て |
|---|---|---|
| t1(2¹⁶ 個の型) | 40秒で時間切れ | 有限だが大きい。同じ形で 2¹⁰ 個は、前の版の77秒が約21秒(取り込み前に測定)。残りの大半は `Reread.lean` の `data`。型ごとに族全体の `eraseDups` を計算している。族ごとに1回にすれば消えるはず(提案) |
| t2-size | `expands without end` | main も断る。`endless` が、使われない型引数の中の型も数える |
| `handoff/cases/e4.yuta` | `the equations of a case do not settle` | `exp/equation-match-2` で変換は通り、照合だけが断る。Codex の E4 と同じ |
| `ix.txt` の `deep` | 断る | 固定された添字の上で2段下を呼ぶ再帰。§3 の形は `course` と組み合わせていない |
| `ix.txt` の `law about it` | 断る | 目標が主語 `k` 自身について述べる法則。動機の中で `one(k)` の型が合わない。等式を引数にした関数に書き直せば通る見込み(未確認) |
| `rc.txt` の `mixed …`、`changing` | 断る | main も断る |
| `design.txt` の `wish-*` | 断る | §8 の 1 |

次の2つは誤りのあるプログラムで、断るのが正しい: `u4`、`ix.txt` の `wrong …`。

## 6. 等式の `match` で、照合の側にない変更

Codex が照合の上で `inject` と `absurd` を消しているので、`exp/equation-match-2` は載せなくてよい。変換の側で使えるものは次の3つ。

- `equationCase`(Terms.lean): `match e { refl => t }` は、`e` を `given` に加えて `t` を検査するだけになった。`match e { }` は `constraints` が矛盾を返せば閉じる。`rewrite` の向きや依存の処理は §2 の `refine` と共有する。
- `checked` の `.cases`: 主語が等式なら、値を計算せず、名前も付けない。
- `handoff/reread-proposal.diff`: `Reread.lean` への提案。Codex の版が正なので、比べるためだけに置いた。

書き換え表と主張 E1〜E6 は `equation-match/README.md`。その中の変換の説明は古い形なので、§2 を読む。

## 7. 確かめたい主張

どれも未証明で、反例探しもまだ。

- **L1(保存)** main 75d43d72 が受理するプログラムは、`exp/limits-4` も受理する。`given` がある枝での `match`、`rewrite`、`let`、同じ値の2回目の `match`、1回だけの値を運ぶ場合を特に探す。
- **L2(健全)** `refine`、`bindGiven`、`recurseWith` が作る項は、受理されれば元の文のとおりの意味を持つ。核と照合が検査するので、誤りは「余分に断る」か「照合との食い違い」として出るはず。
- **L3(停止と費用)** `refine` は止まる。入れ子の `match` で、失敗した枝の試し直しが指数にならない。`.stop` の時は `matrix` の枝を2回変換しない作りだが、`recurse` の試し直しが入れ子になる場合は測っていない。
- **L4(順番)** 等式の順番を入れ替えても受理は変わらない。u6-a と u6-b は両方通る。残った等式は順に1回ずつ使うので、一般には成り立たない疑いがある。反例を探す価値が高い。
- **L5(再帰)** `runsLocked` が偽なら、待たせない形の項を核が受理する。届かない行を除いた形は、元の関数と全部の入力で同じ答えを返す。
- **L6(固定された添字)** `asks` を入れた動機で受理された関数は、部分に対してだけ自分を呼ぶ。
- **L7(型の数え上げ)** 同じ `instance_` の呼び出しの中で宣言した型の先は調べなくてよい。前から宣言済みの型は、穴が埋まると参照先が増えるので調べ直す。この区別を外すと「a hole filled at the type around it」の試験が落ちる。
- `fix/limits-2` と `fix/limits-3` の主張は `README.md`。

## 8. 見つかっていて、まだ直していない制限

直す順。1つずつの場合分けではなく、一般の形で消す。

1. **再帰の動機を `Π (i : 番号). Rᵢ` にする**(`LanguageLimitsRecursion.md`)。先頭以外の `match` での再帰、`let` や関数の中の再帰、互いに呼び合う関数の型の違いが消える。始める前に §5 の主張 1〜5 の反例探しが要る。例: `cases-design.txt` の `wish-*`。
2. **部品を射として扱う**(UK-H62)。型の穴を既にある型で埋める、法則を2つの Proof に分ける、など。`Proof` だけが別の `Impl` を使うと断る件(`README.md` §9。別のスレッドの報告で、こちらでは実行していない)もここ。
3. **`let` の変数を値のある仮定として扱う**。`let b = S(a)` の後の `Vec(b)`。核の `redex` は既にこの形なので、変えるのは変換だけの見込み。
4. **`run` の引数を、使うモジュールを全部見る式として検査する**。広く許すかを先に決める。
5. **照合の固定の上限 256 と 1000**。入れ子の深さの上限に替える。証明にも 256 が書かれている。
6. **組どうしの等式**: `(a, b) == (c, d)` から `a == c` が出ない。`indexStep` に組を足す案(`eqm.txt` の `pair eq`、`eq2.txt` の `pair`)。
7. **`t2-size`** と、空の `match` を照合が断る件(`reread-empty-arms.patch`、照合の作業に含める)。

採用しないと決まっているもの: `type-recursion.md` の K1〜K5。後回しのものは `LanguageLimitsRecursion.md` の表の後。

## 9. 道具

`handoff/tools/` に置いた。パスはこのスレッドの `~/w/{y,o,s}` のままなので、使う場所に合わせて書き換える。`y` が新しい版、`o` が main の clone。

- `cmp.py`: one_limits の全プログラムと Examples を2つの版で走らせ、終了コードと文面の違いを出す(`CODE`、`TEXT`)。§4 の492個はこれ。4並列でメモリ不足による強制終了が起きたので、並列を減らすとよい。
- `r.py FILE`、`r_o.py FILE`: `## 名前` で区切った例の束を、新しい版と main で走らせる。`| --run f x` は新しい `yuta run` の形に直して渡す。
- `codex.py w/y [絞り込み]`: Codex の `limits/THREE.txt` の全部の例。前と終了コードが違うものに `*` を付ける。
- `types_n.py N`(2ᴺ 個の型)、`instances_n.py N`(型引数が N 個の再帰): 時間の測定用。
- `terms.py`、`pairs.txt`: 2つの書き方の核の項を比べる。項を表示する改造版が要り、そのままでは動かない。

例の束は `handoff/cases/` と、この場所の `cases-*.txt`。Codex の例は `/mnt/project-files/yuta-v5/codex/2026-12-27/limits/limits/`。
