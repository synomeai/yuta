# 主張5　Careful は利用者の読む約束を言えているか

## exp/outside を main に入れる前に直すべきこと

**「何も失敗しなければ成功する」という一般の説明は、今の4法則からは出ない。** [Gate](scripts/world-record/old/Gate.yuta) は `makes` と `says` が Copy と同じで、1片を受け取って EOF を迎えると1を返す。2片を受け取って EOF を迎えると永久に Discard を頼む。どちらにも失敗も無応答もない。4法則はすべて `yuta` が受理した。具体的な Copy 自身は通常の有限入力で成功する。

1. 利用者が先に出力関数と番号の意味を指定し、道具にその契約を証明させる。汎用のまま入れる場合も「Careful を埋めた」だけでコピーや 0/1/2 の意味を認定しない。確認対象に `makes` と `says` を含める。
2. `finishes` の証人を、実際の問いに沿って有限個の片を順に渡し、EOF を1回だけ返す実行に限定する。今のままなら説明を「各片列に対して、ある `Smooth` 列で成功する」に弱め、Copy の通常時の成功には `Safe.closes` を明記する。
3. 「2 は無応答のときだけ」を残すなら、2 に入る遷移の根拠を示す。現状は Copy の `next` と `act` から確認できるが、`Told` の `Unsure` には原因がない。

[修正案](scripts/world-record/old/Strict.yuta)、[正常実行の一意性と停止の一般証明](scripts/world-record/old/Normal.yuta)、[Copy の証明](scripts/world-record/old/StrictCopy.yuta) は `checked`。`start/turn/next` と状態の定義は元の Copy と同一。以下は模型についての結果で、ホストや実ファイルの検査はしていない。

## 後でよいこと

- 失敗後の停止期限、再試行の可否、一時ファイルの消去を、どこまで共通の約束にするか決める。修正案には Copy に合わせてすぐ失敗を報告する版を含めた。無応答時にも一切残さない契約は現行 Copy 自体が満たさない。
- 操作回数や一時ファイルへの余計な書き込みは、見える中身だけを約束する用途では別の要件。必要な利用者だけが手順も指定できるようにする。
- 旧版の補題を他の部品が名前で使えるようにするかは別途扱える。旧版の Copy が示していた数学的な文に欠落は見つからなかった。

## 8つの答え

### 1. makes を決める人

**当たり。** `Erase` は任意の入力を読み、`makes(arg, read) = End` として実際に空にする。一般の変換器に定数関数を許すのは仕様表どおり。利用者がコピーを頼むなら `makes(arg, read) = read` を先に固定するか、選んだ関数との一致を別に確認する。単に「非空の入力なら非空の出力」を足しても別の変換を防げない。

### 2. says、番号、Either

**一部当たり。** `Swap` は 0 を Same、1 を Placed とする。`Other` は成功を42で知らせる。`Vague` は通常の対応のまま、Read・Write・Commit のどの失敗でも2を返す。`Unsure` が要求するのは `Either` との一致と `Fits` だけで、道具がどちらかを知っていてもよい。

一方、全番号を Either とする案は外れ。[Consequences.onePlaced](scripts/world-record/old/Consequences.yuta) は `finishes(End, End, Last)` から `(n: Byte, says(n) == Placed)` を取り出す。常に Either なら異なる構成子を結ぶ `Either == Placed` が必要になる。Same や Either の番号を必ず使うという対称な要求はない。

最小の直しは利用者が番号表を固定すること。ただし Copy の `_ => Either` は 3〜255 も許す。返せる番号の範囲と「2 になるのは Commit の Silent のときだけ」は遷移について別に指定する。

### 3. Smooth と停止

**当たり。** `go` は次の選択まで固定すれば決定的。`Smooth(cs,p)` は `cs` が Works と Hands だけからなり、Works を消した Hands の列が `p` になることしか調べない。どこで何を尋ねたか、何が返ったか、停止したかを見ない。

- `Last` に対しては Works だけ。`finishes` があるので Works を続ければ有限歩で Placed に達し、その後は静止する。短い接頭辞でまだ Ask なのは反例ではない。`Piece(Last, End)` は同じバイト列でも別の入力で、Read に対する `Hands(End)` は `Got(End)` であって EOF ではない。
- Works は Read なら EOF、Write や Commit なら Done。余分な Works は無害な待ち時間とは限らない。Hands は Write や Commit では Failed、Discard では無視されて Done。停止後の Hands さえ片に数える。例えば Copy に `WWE` を与えると空片を一度も読まずに `Piece(Last, End)` の成功条件を満たす。
- 元の Copy でも `WHW` は Smooth で1になる。Commit に Hands を渡したため実際に失敗しており、これは「無故障」の反例とは区別する。`Gate` の `HW` と `HHW` の後の Works の繰り返し、`Blank` の `WEW` は実際に無故障。`Blank` は EOF 後の再読すらしない。
- `Choices` は有限。無限列の値は使わず、停止しない場合は到達する状態と任意の有限な続きでの不変性を証明した。無限に片が供給され EOF が来ない場合まで停止を求めると通常の Copy も通らない。

最小の直しは `Smooth` を問いに依存させること。全接頭辞で停止を要求する全称量化は強すぎる。下の修正案では存在量化を残せる。

### 4. 失敗・無応答の後

**当たり。** `Gate.failed` と `Gate.silent` は初手の Breaks と Quiet の両方で Spin に入る。`forever` と `asking` により以後の任意の選択で Ask(Discard) のまま。機械生成した `Stall` でも失敗処理が同じ要求を繰り返す。`Silent` は模型上は1歩で届く応答で、外側での待ち時間は扱っていない。

失敗時にすぐ終わる方針なら「直ちに Stop、または Discard の次に Stop」を課す。再試行を許すなら失敗後の残り歩数の上限を与えるなど、別の進行条件が要る。

### 5. whole、再読、Commit、書き込み

**最初の EOF より前の Commit だけは外れ。** [Consequences.noEarly](scripts/world-record/old/Consequences.yuta) は到達した `whole = 0` の状態で `turn(s) == Ask(Commit)` を仮定し、`End == More(7, End)` を導く。`blind/same` により、同じ引数・選択列なら旧内容を変えても状態、read、whole、temp は同じ。次を Works にすれば target は temp。`prior` により EOF 前は旧内容でなければならず、`forced` でその同じ temp が任意の旧内容に等しくなる。旧内容が偶然一致する1実行だけでは逃げられない。

**ほかは当たり。** `whole` は一度でも EOF があった印。以後の `Hands(b)` は read を伸ばし、印を消さない。`Gate.stale` は `WHWW` で EOF、Got、書き込み、Commit と進み、最後の Got の後に EOF を待たず0になる。`Erase` は Commit 成功後に非空の Write、Discard、2回目の Commit を行う。どの時点も自分の `Fits` に収まる。再読禁止には `Read ⇒ whole = 0`、再設置禁止には成功した Commit の直後に停止する規則が小さい。単に `whole` をリセットするだけでは再読そのものは防げない。

### 6. 一時ファイル

**当たり。** `Dirty` は Commit が失敗しても Discard せず1になる。`Before` は temp を制約しない。`finishes` の `temp = End` は選ばれた成功列にしか効かない。さらに元の Copy でも `HWWL` は2で停止し、temp に読んだ1バイトが残る。leftover が任意の片列について同じことを示す。

内容だけなら停止時に必要な番号について `temp = End` を要求する。Discard 自体が必要なら遷移で指定する。2 でも必ず空にするには Copy の Silent 後にも Discard を挟んでから2を返す変更が必要。模型の End はファイルの不存在まで表さない。

### 7. Good を空または常に真にする

**どちらも通らない。** 空なら `starts(End, End)` を作れない。全ての引数で真なら、`s = start(End)`、旧内容 End、`whole = 0`、target が1バイトという瞬間にも `tells` が要る。どの Turn からも `Fits` が出るので矛盾する。`Consequences.notTrivial` がこの仮定から `More(7, End) == End` を導く。到達不能な瞬間にも `tells` が適用されるのが要点。Good の形は実装者に任せてよい。

### 8. 文書の3文と証明の範囲

`Promises.always` は任意の有限列で Good を保つ。`good` は実行結果の等式で書き換え、`told` は `tells` を適用する。ここに `finishes` は使われない。`Told` の全構成子から `Fits` が出ることも `Consequences.every` で検査した。

| [文書](../docs/surface/outside.md) の要旨 | 一般の Careful | 具体的な Copy に必要な根拠 |
|---|---|---|
| どの時点も元のままか、読み終えた全部 | 各時点で target は old、または `whole = 1` かつ現在の `makes(arg, read)`。最後の片の後の EOF までは言えない | `makes = read` と、EOF 後に読み戻らない遷移。模型の各歩の境界について成り立つ |
| 0 は写した、1 は元のまま、2 は無応答で不明なときだけ | `says` 相対の値の保証。番号も原因も固定しない | 0/1 の内容は `says` と `told`。2 に初めて入るのは Closing で Silent のときだけと `next` と `act` を照合する。`MaybeDone/MaybeNot` だけでは原因は出ない |
| 何も失敗しなければ0 | `always/told` は停止を言わず、`finishes` を足しても Gate が通る | 任意の有限の片列について `Safe.reading/closes` がちょうど通常の選択列で0を示す |

「どちらかわからない」は、同じ Silent が付け替えの成否どちらでも返り得るという意味に限る。元と出力が同じなら結果のバイト列は一致する。知識や異なる2つの中身の存在は証明していない。文書の「何もしない道具」は、最初から停止するだけなら `whole = 1` にできず排除されるが、役に立つ変換や通常時の進行までは保証されない。

## 受理された反例と再現

以下はすべて元の `Careful` の4法則が埋まったもの。`W = Works`、`H = Hands([7])`、`E = Hands(End)`、`B = Breaks([7])`、`L = Quiet(0)`、`D = Quiet(1)`。`[x]` は `More(x, End)`。左から時間順で、観測時の引数は End、旧内容は [9]。

| 道具 | 列 | 観測または証明 |
|---|---|---|
| [Gate](scripts/world-record/old/Gate.yuta) | `HW` | Got([7]), Eof で1、target は [9]。同じ1片に `WWHWWW` なら0。最初の2回の EOF を利用した後者を `finishes` が選ぶ |
| Gate | `HHW` | Got, Got, Eof を経て Spin。以後 Works だけでも終わらない。`two/forever/asking` |
| Gate | `B`、`L`、`D` | 直ちに同じループ。`WHWW` なら古い EOF の印で再読後に成功 |
| [Blank](scripts/world-record/old/Blank.yuta) | `WEW` と `EWWW` | 両方とも同じ空片1個の Smooth。前者は Write 成功、空片を受け取り、Discard 成功で1。後者は Write が Failed、Discard、EOF、Commit で0。空片を読み渡さずに `all(p) = End` が合う |
| [Erase](scripts/world-record/old/Erase.yuta) | `HWWWWW` | 非空入力を読んでも空にして0。3歩後に target はすでに空、その後 Write([7])、Discard、Commit |
| Swap | `BW`、`WW` | 前者は EOF 前で元のまま0。後者は空を設置して1 |
| Other | `WW` | 成功を42で報告 |
| Vague | `BW` | 読み取り失敗、Discard 成功で2。Silent は一度もない |
| Dirty | `WB` | EOF 後の Commit が失敗、temp は [7] のまま1 |
| Stall | `BW` | 読み取り失敗後、Discard 完了後も Dropping。`loop` は任意の続きで変化しないことを示す |

Gate と Blank は恒等変換かつ Copy と同じ番号表なので、利用者側でこの2つを固定するだけでは防げない。Swap と Erase は各自の宣言には正直であり、コピーとして一律に扱う利用者の解釈を破る。**自分の `says/makes` に照らした `Told/Fits` の違反はない。**

### 実行方法

リポジトリのルートで、ビルド済みの `.lake/build/bin/yuta` を使う。全件は次の1行。

```sh
LEAN_NUM_THREADS=2 python3 research/Outside/claim5/search.py
```

search.py は Copy と Safe から番号・失敗処理と対応する不変条件や証明を機械的に変えた5個を作る。元の Copy と手書きの3個を合わせて9個。各候補は `checked` だけを受け付け、`checked, open` や穴、検査失敗なら試験を止める。証明を削らず [Observe.now](scripts/world-record/old/Observe.yuta) で実際の `run` を `--run` し、Python は列挙と結果判定を担う。途中の問いは各接頭辞の観測から取る。6種類の選択で長さ0〜4の全1,555列、計13,995組と、別途長い列を実行した。実行は直列で一時生成物は同じディレクトリ内に置いて消す。

`smooth-nonzero` は選択の形だけで判定する。`normal-nonzero` は EOF 前の Read にだけ Hands または Works、ほかの問いには Works を使っても0以外で停止した例。`partial-or-wrong` は恒等コピーを基準にした判定で、`dirty-2` は2で一時内容が残った印。ループの表示は既知の到達例を確認したもので、非停止の根拠は各道具の帰納法。有限探索だけで全入力の正しさや非停止を結論していない。

単独で確かめる例。生成版は `--emit Swap` の名前を Other、Vague、Dirty、Stall に替えてもよい。各道具は同じ Spec を埋めるので別々に渡す。

```sh
export LEAN_NUM_THREADS=2
d=research/Outside/claim5
y=.lake/build/bin/yuta
set -- Examples/Word/Word.yuta Examples/Word/Bytes.yuta Examples/Outside/System.yuta \
  Examples/Outside/Tool.yuta Examples/Outside/World.yuta
"$y" "$@" "$d/Strict.yuta" "$d/Normal.yuta" "$d/Reject.yuta" "$d/StrictCopy.yuta"
set -- "$@" Examples/Outside/Careful.yuta
"$y" "$@" "$d/Gate.yuta" "$d/Consequences.yuta" "$d/Adapter.yuta"
"$y" "$@" "$d/Gate.yuta" "$d/Observe.yuta" --run Observe.now 'Then(Then(Now, Hands(More(7, End))), Works)'
p=$(mktemp "$d/candidate.XXXXXX")
python3 "$d/search.py" --emit Swap > "$p"
"$y" "$@" "$p" "$d/Observe.yuta" --run Observe.now 'Then(Then(Now, Breaks(More(7, End))), Works)'
rm "$p"
```

## 並べ替えの前後

`../OLD18/Examples/Copy/` の6ファイルは各々 `git show 18dcf27:Examples/Copy/…` と同一だった。旧版全体も `LEAN_NUM_THREADS=2 .lake/build/bin/yuta ../OLD18/Examples/Copy/*.yuta` で `checked`。比較対象は元の版が宣言した law。下表の「同じ」は型名や構成子の翻訳後の意味で、2つのプログラムを同一環境に連結して型の同一性を証明したわけではない。

### 定義と接続

- World の Bit、Byte、Bytes、cat は Word / Bytes に分かれた。Request、Reply は System へ移り、Append は Write。Read・Write・Commit・Discard の各分岐で `act` の応答と4欄の更新は同じ。Choice、Answered、Files の対応もそのまま。
- Copy の `ask/Next` は `turn/Ask`、`Copied/Kept/Unsure` は `0/1/2`。引数は無視される。旧5状態と各応答の分岐はこの対応で一致する。新しい Ended は任意の Byte を取れるが、Copy.Good の停止時の構成子は0、1、2に限定される。旧 Result の3択をすべての Tool に要求する型上の制限はない。
- 旧 Safe の Choices、Moment、hear、go、run は Careful へ移動。初期値は `begin(End, old)`。Good の8構成子は同じ添字に arg が増えただけ。Reading と Writing の w が任意なのも旧版どおり。Piece の引数を `(b,r)` から `(r,b)` に入れ替えると all と Copy の smooth の順序は同じ。
- [Adapter](scripts/world-record/old/Adapter.yuta) で Plain の start が Of で包み、turn が同じ問いを出し、任意の Reply に対し next が再び Of で包むことを3本の `refl` で確認した。帰納的にループから見た応答は保存される。Plain 自体は Tool しか要求せず、Tool 一般が Careful であるという逆向きの根拠にはならない。
- Make の reply、choice、more、got、hands、breaks、after、from は法則なしの構成用関数。削除による同名 API の消失はある。Work は import の変更で計算は同じ。両方とも旧 law の欠落はない。

### 旧 law 全12本

Legacy.inc は `Safe` 内で旧引数に特殊化して補題を使い直す。補助関数が見えるように試験用コピーの閉じ括弧の前にだけ挿入する。`alwaysOld` は一般の [Consequences](scripts/world-record/old/Consequences.yuta) 側に置いた。

| OLD18 | 旧版が示した文 | 新版での根拠 |
|---|---|---|
| Safe.assoc | cat の結合則 | Safe.assoc。同文 |
| Safe.keeps | 任意の Good な時点と選択で1歩保つ | Copy の keeps を arg = End で特殊化 |
| Safe.always | 初期値から任意の有限列で Copy.Good | Promises.always を同様に特殊化。基底は starts、帰納段は keeps |
| Safe.reading | 各片を読んで書いた直後は Reading、whole = 0、read = temp = all(p)、target = old | Safe.reading。具体的な smooth も同じ |
| Safe.finishes | その列に Works を2個足した時点で Copied、whole = 1、temp = End、read = target = all(p) | **Safe.closes** が確定した列と Ended(0) を保存。一般の finishes 単独では出ない |
| Limits.wraps | 255 + 1 = 0 | 同じ Work.add |
| Limits.grows | 255 は 255 + 1 より小さくない | 同じ less と Work.add |
| Limits.forgets | 256バイトの size が空と同じ | 同じ many と1バイトの size |
| Limits.lets | wrong(250,10,100) = 1 | 同じ wrong |
| Limits.stops | inside(250,10,100) = 0 | 同じ inside、sub は Work.add を明記 |
| Limits.xorSwap | 任意の2ビットで xor の交換則 | 同じ場合分け |
| Limits.carrySwap | 任意の3ビットで carry の最初の2引数を交換できる | 同じ場合分け |

したがって **Copy の証明一式では12本とも残る**。弱いのは公開した一般の契約から読める範囲。特に抽象的な Good の中身も、旧版が指定した正確な成功列も、`Promises` と4法則だけを使う側には渡らない。Limits はもともと具体例5本とビットの恒等式2本で、`inside` の全範囲での正しさやファイル処理の証明ではない。

## 直した約束と正常実行の一意性

**利用者への約束**　有限の入力片列を決めると、正常な実行はどこから続けても同じ終点に着く。そこで番号は0、写す先は `makes(arg, all(p))`、一時内容は空になる。

[Strict.yuta](scripts/world-record/old/Strict.yuta) と [StrictCopy.yuta](scripts/world-record/old/StrictCopy.yuta) の定義・証明は変更していない。[Library Normal](scripts/world-record/old/Normal.yuta) は Strict の `Careful` を使い、個別の道具の状態も Good の構成子も参照しない。正常時に使う道具側の法則は `finishes` だけ。検査時には Copy で全ての穴を閉じた。

- 利用者が `Policy` で `makes`、`says` と失敗時の手順を指定する。ここでは恒等コピー。道具は状態、操作、Good と法則の証明を持つ。
- `Smooth(a,o,x,r,w)` の `r` は**そこまでに渡した片**。Read に Hands を渡す Hand と、Read に Works を渡す Finish は EOF 前だけ。Work は Read 以外の Ask に Works を渡す。停止後はどの選択も足せない。空片も1片として数える。
- `opening/follows` は別途、最初は Ask、EOF 後の再読は禁止、Commit は EOF 後だけとする。Read/Write の失敗・無応答と Commit の明示的な失敗は Discard に進み、次に1。Commit の成功は直ちに0、Silent は直ちに2。この2では temp が残り得る。

### 利用者向けの法則

`a` は引数、`o` は旧内容、`p` はこれから渡す分も含めた有限の片列。`Normal.succeeds` の文は次のとおり。

```yuta
law succeeds(a: Bytes, o: Bytes, p: Chunks):
  (y: Choices, (Success(a, o, y, p), (x: Choices) -> SoFar(a, o, x, p) -> Prefix(x, y)))
```

`Success` は `Smooth(a,o,y,p,1)`、終状態 `At(s, Files(all(p), 1, End, makes(a,all(p))))` と `turn(s) == Stop(0)` をまとめたもの。`SoFar` は EOF 前なら `p` の先頭部分を渡した正常列、EOF 後ならちょうど `p` を渡した正常列。`Prefix(x,y)` は x に右から0歩以上足すと y になること。

**先に1本の有限な成功列 y が決まり、すべての正常な途中経過 x がその接頭辞になる。** `continues` は実際に残りの列 `rest` を返し、`Success(a,o,append(x,rest),p)` を示す。`limit` はすべての x に共通の歩数上限 `length(y)` を与える。長さは桁あふれのない自然数。したがって同じ有限入力について、正常なまま別の結果に進んだり、いくらでも長く要求を続けたりはできない。外から選択を渡すのをやめた場合の実時間や、片が無限に来る場合の停止は主張しない。

### 証明の流れ

1. `split` は正常列を「最後に片または EOF を受け取った所まで」と「その後の Read 以外の Works」に分ける。まだ一度も読んでいなければ前半は Now。`Steps` は後半の各歩で実際に `nonread == 1` だった証拠を持つ。
2. `compare` は同じ `(r,w)` の2列について、片方からもう一方へ `Steps` で進めることを、片方の `Smooth` による帰納法で示す。片または EOF を受け取る直前は両方とも Read。短い方からもう1歩 Work ができると矛盾するので、直前の列が一致する（`meet`）。渡す片または EOF も同じだから、その1歩も一致する。停止同士でも同じ論法が使える。
3. `unique` により同じ p で EOF 後に停止する正常列は、番号を仮定せず**列そのものが等しい**。`stopped` は一方に `finishes(a,o,p)` の証人を置いて、任意の停止した正常列に `Stop(0)` とファイル4欄の等式を移す。これが問1。
4. `bounded` は `Smooth(a,o,x,p,w)` の x が EOF 後に停止するどの正常列の接頭辞にもなると示す。`w = 1` なら停止した側からは延ばせない。`w = 0` なら相手の EOF 直前の Read までで比較する。`within` は未配達の片がある場合にも広げる。これを `finishes` の証人に適用したものが問2・3の `succeeds`。同じ入力の任意の2つの `SoFar` が互いに比較できることも `comparable` で導いた。

### w = 0 のとき（問4）

すでに渡した列を r とする。**ここで入力が尽きるなら `finishes(a,o,r)` で足りる。** `waiting` は現在から Read 以外の Works を有限回続けると次の Read に着くこと、`stillAsking` は今はまだ停止していないことを示す。次の Read に Works を渡すと EOF になる。

まだ片が続くなら、`finishes(a,o,r)` の証人は次の Read で EOF を返すので、その先まで使うことはできない。`Part(r,p)`（r は p の片単位の接頭辞）があれば、`toRead/beforeEof` が残りの片の数について帰納し、現在の列が **任意のそのような p** の成功列の接頭辞になると示す。この場合は `finishes(a,o,p)` を使う。`all(r) == all(p)` だけでは空片や区切り方が失われるので代用できない。

### 旧反例はどこで落ちるか

[Reject.gate](scripts/world-record/old/Reject.yuta) は `Now`、`Hands(b)` の後、さらに Works の後の観測が順に Read、Read、Stop(1) なら、Hand と Finish で正常列を作り、`stopped` と合わせて空の型 `Never` を導く。[Gate の gateTrace](scripts/world-record/old/Gate.yuta) はまさにその3観測を任意の引数・旧内容・片について実装から示す。`Reject.blank` も EOF 前の停止を `stillAsking` で反証する。どちらも `follows` を使わない。

さらに `Reject.obeys` は任意の到達列と次の選択で `Policy.allowed == 1` を `Promises.always` と `follows` から導く。search.py の `refute` は旧版の道具と証明を残し、修正版と同じ Policy を読み込んだ試験用コピーに `violates道具名` を足す。表の列の最終歩で **実装を評価すると `allowed == 0`** になることを任意の引数・旧内容について `refl` で検査した。8本とも `checked`。Good を選び直しても到達した時点を除外できない。表の記号は上の反例と同じ。

| 道具 | `follows` への反証列 | どの要求に反するか |
|---|---|---|
| Gate | `HW` | Read に EOF が来た直後に1。`finishes` にも反する（`Reject.gate`） |
| Blank | `BW` | 最初の Write が失敗し、Discard の後にまた Read。別の正常列 `WEW` で EOF 前に停止するため `finishes` にも反する（`Reject.blank`） |
| Stall | `BW` | Discard 後に再び Discard。失敗後だけのループなので正常時の上限では排除されない |
| Swap | `WW` | Commit 成功後に1。正常停止が0である `stopped` にも反する |
| Other | `WW` | Commit 成功後に42。`stopped` にも反する |
| Vague | `BW` | Read 失敗後の Discard で2。Silent で終わった Commit はない |
| Dirty | `WB` | Commit 失敗後、Discard を求めず直ちに1。`Same` だけなら元のままでも通る |
| Erase | `HWW` | Commit 成功後に Write。さらに `HWWWWW` では非空入力に対して空で正常停止し、固定した `makes` と `stopped` にも反する |

### 再検査

上の全件試験で一般の証明、旧 Gate の観測、8個の遷移の反証も順に検査する。一般の法則と Copy だけを確認する場合は次で `checked` になる。

```sh
d=research/Outside/claim5
LEAN_NUM_THREADS=2 .lake/build/bin/yuta Examples/Word/Word.yuta Examples/Word/Bytes.yuta \
  Examples/Outside/System.yuta Examples/Outside/Tool.yuta Examples/Outside/World.yuta \
  "$d/Strict.yuta" "$d/Normal.yuta" "$d/Reject.yuta" "$d/StrictCopy.yuta"
```

依頼の証明に未完の箇所はない。2つの添字付き証拠に直接辞書式再帰を使ったときに、到達不能な枝を要求された。小さい再現例と対照例 を残した。`split` を先に証明する形にすると、`Smooth` の意味や添字の順を変えずに済んだ。
