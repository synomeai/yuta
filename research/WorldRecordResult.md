# Careful の記録から何が言えるか

> **この報告の後に変えたこと(2026-12-27)。** 番号の分離は、使う側の `Wanted` の法則 `apart` になり、`Promises.numbers` が使う。なければ断られるので、`Collision` は今は断られる例である。
> ホストは、一時ファイルを消せなければ番号を返さず 3 で終わる。書き込みの失敗の後と、付け替えの誤りの扱いも直した([説明](../docs/surface/outside.md))。Write の返事が失われる場合は、今のホストでは起こらず、`World` もそのままである。

**旧8例はすべて排除できた。手順と番号の解釈まで広げると反例がある。** 同じ内容の二度の設置、設置後の書き込み、返事がなくても中身が確定している場合の `unsure` は通る。使う側が番号を重ねても通る。実ファイルの故障にも模型の外に出る例がある。

| 依頼 | 状態 | 検査したもの |
|---|---|---|
| 0 | `checked` | [Promises.finishes](../Examples/Outside/Careful.yuta) と [Copy の4法則](../Examples/Copy/Safe.yuta) |
| 1 | `checked` | [Flow の3法則から Flows の4法則](scripts/world-record/Flow.yuta)。[恒等変換](scripts/world-record/CopyFlow.yuta)で閉じた |
| 2 | `checked` | [wc](scripts/world-record/WcFlow.yuta) と [指定された出力](scripts/world-record/WcWanted.yuta)の一致、Flow、Careful、元の `Decimal.show` との一致 |
| 3 | `checked` | [grep](scripts/world-record/GrepFlow.yuta) と [行ごとの選択](scripts/world-record/GrepWanted.yuta)の一致、Flow、Careful。任意の切り方を含む |
| 4 | `checked` | [Strict から Careful](scripts/world-record/FromStrict.yuta)。[Strict を埋める写し](scripts/world-record/StrictCopy.yuta)も検査 |

リポジトリのルートで、ビルド済みの `.lake/build/bin/yuta` を使う。

```sh
LEAN_NUM_THREADS=2 python3 research/scripts/world-record/check.py
```

[check.py](scripts/world-record/check.py) は16件を直列に実行する。各回60秒を上限とし、終了値0かつ出力が `checked` だけのときに通す。単独では実装が足りない Spec にも証明付きの実装をつなぐ。試験用の `--run`、ホスト、旧版、下記の不具合再現、後回しの [DigitsSaid](scripts/world-record/DigitsSaid.yuta) は含めない。依頼0〜4に穴はない。`DigitsSaid` の `?back` と `?before` は残っている。

最終の一括検査では wc が37.60秒、grep が13.06秒だった。別に [軽い試し](scripts/world-record/smoke/flowtry.py) も法則を外さず、wc は実際の十進出力を使う形に直した。wc と Python、grep と手元の grep の比較は各305件で差が0件。これらの比較は証明件数に含めていない。

## 先に調べた反例

対象を [説明にある停止時の表](../docs/surface/outside.md) と、指定の `World.act` の下での有限入力に限った。この範囲では文の変更が必要な反例は見つからなかった。`World`、`Careful` の Spec、`Flow` の法則、3つの `Wanted`、既存の `turn` と `next` は変えていない。以下の強化案に依存する証明はしていない。

### 旧8例を退ける法則

[Necessary.every](scripts/world-record/Necessary.yuta) は実装を見ずに、任意の履歴の終点が `Required` を満たすことを示す。`starts` と `keeps` から `always` で得た `Good` に、`tells` と任意の残りの片に対する `ends` を適用する。

[reject.py](scripts/world-record/reject.py) は新しい定義のうち `Good` より前をそのまま使い、候補の状態と遷移を入れる。5例は Copy からの差分、3例は old の状態と遷移。各候補で同じ `Required` の定義を読み込み、`impossible : Required(badMoment, End, [9]) → Never` を検査した。これで任意の不変条件に必要な帰結と、その帰結の否定を別々に検査できる。候補が4法則を持つという仮定を Spec の穴に置いてはいない。例えば `python3 research/scripts/world-record/reject.py Gate` で生成文を読める。

引数は空、元の内容は [9]。`W` は Works、`H` は Hands([7])、`E` は Hands(End)、`B` は Breaks([7])。左から時間順。

| 候補 | 履歴 | 矛盾 |
|---|---|---|
| Swap | BW | EOF 前に読み取り失敗、破棄後に成功の0 |
| Other | WW | 空を設置して42。番号表にない |
| Vague | BW | 2だが記録は Badly。付け替えの無応答がない |
| Dirty | WB | Commit 失敗で一時内容 [7] を残して1 |
| Stall | B | 以後は Discard のまま。`loop` が任意の歩数で停止判定0を示し、残り Last の `ends` と矛盾 |
| Gate | HW | 失敗のない EOF で1。別に `noStale` が WHWW で古い EOF を使う0も排除 |
| Blank | WEW | 空片は EOF ではない。正常な Write、Got、Discard の後に1 |
| Erase | HWWWWW | 入力 [7] に対して空を設置して0。最初の設置時点ですでに Fits を破る |

### 新しい約束でも通る道具

[Repeat](scripts/world-record/Repeat.yuta) は全部を先に読み、EOF を2回続けて待つ。読み取り失敗なら再読し、書き込みや設置の明示的失敗なら破棄して書き直す。設置が一度成功すると同じ全内容をもう一度書き、再び設置する。4法則を検査した。

* `afterFirst`、`again`、`twice` は任意の片と元の内容について、EOF 後にその片を受け取り、改めて EOF を確認し、設置、書き込み、設置と進めることを示す。途中も target は元か全出力。設置回数や更新時刻は表の対象外。これを禁じる用途には「Commit の Done の直後は Stop」を追加する。再読自体を禁じるなら「Read の直前は whole = 0」も必要になる。
* `known` は二度目の Commit が Quiet(0) で、正しい target と同じ一時内容を残して2になる。Quiet(1) でも target は同じ。無応答という根拠はあるが、内容を知らないことまでは言えない。一般に `Unheard` は過去の記録で、その後の成功でも消えない。最後の設置の無応答だけを理由にしたいなら、最後の Commit の結果を別に記録する。中身が実際に二通りあり得るという要求は、同じ観測を持つ二履歴に関する別の性質になる。
* 正しい番号表での成功は EOF 後、target が全出力、一時内容が空であることを要求する。途中の失敗を回復して成功することは許す。1でも一時内容は空。2のときだけ残せる。空のファイルとファイルの不存在はともに End である。
### 番号と入力、停止の境界

[Collision](scripts/world-record/Collision.yuta) では `code = kept = unsure = 0`。同じ Stop(0) に対し設置済み、読み取り失敗、設置の無応答の3通りの `Told` が作れ、恒等変換の Flows も4法則を満たす。いずれか一組だけの衝突でも、対応する二つの区別が失われる。`Told` は成立する構成子が一つあればよい。

**番号の分離は使う側の Wanted の検査に置くのがよい。** シェルが3種を区別する用途なら、使う側が `kept ≠ unsure` と、すべての `a,r` について `code(a,r) ≠ kept` および `code(a,r) ≠ unsure` を示す。Copy と wc は 0 / 1 / 2、grep は {0,1} / 2 / 3 で分離している。利用者が Wanted を同梱することも必要。新しい分離条件は今回の証明の仮定にしていない。

* 空入力 Last は最初の Read で EOF。空片1個は Got(End) の後に EOF。どちらも `finishes` に含まれる。定数出力の道具も正常に止まるには EOF が要る。`Necessary.cannotSkip` により Well かつ whole = 0 ではどの番号でも停止できない。入力を読まなくてよい用途には入力不要の契約を別に設け、出力と成功番号の両方が入力によらないことを条件にする。
* 元と全出力が一致していれば、EOF 後に temp が空で成功を返すこと自体は Placed に合う。ただし Tool は元の中身を受け取らない。同じ引数と Choice 列なら Reply 列も状態も元の中身によらない。設置を一度もしなければ target は常に元のままなので、別の元の中身で失敗する。一般の「同じなら省略」には比較する要求などが必要になる。
* 空の Good は starts が作れない。狭くしても `Promises.always` がすべての有限履歴を含める。広げれば到達不能な時点にも義務が増える。`Necessary.notAll` は whole = 0、target = [7]、old = End の時点をどの状態でも含められないことを示す。
* `ends` の歩数は時点と残りの有限片列ごとに存在すればよい。停止済みなら Enough でよく、失敗後に残りをすべて消費する要求もない。`Repeat.waiting` は読み取り失敗が何度続いても再読を頼む。以後ずっと正常なら止まるので矛盾しない。無限入力や、外側で応答を待ち続ける時間も対象外。

### World と実ファイルの差

[Limits](scripts/world-record/Limits.yuta) は次の境界を法則で確認する。実ファイルについては [ホストのコード](../Tests/Host/Main.lean) も照合した。ホストで実ファイルの設置や削除は実行していない。

| 場合 | 現行の模型と、適用範囲を広げる場合の案 |
|---|---|
| EOF 後の追記 | 次の Read で Hands が来れば空片でも whole を0に戻す。前の EOF だけでの設置は防げる。再読しなければ追記は観測されない。0の意味は受け取った全部で、固定時点のスナップショットの保証はない |
| 返事を失った Write | `noLostWrite` は空から [7] を書き、Silent で [7] が残る応答がどの選択にもないことを示す。Quiet(1) でも temp は不変。Breaks は部分書き込みを表せるが Failed を返す。現ホストの Write は Done または Failed。一般の無応答を扱うなら Quiet(1) では追記し、部分書き込みも含めるなら Silent と残った内容を組にする選択を用意する |
| 削除失敗 | `noLeftover` は Discard が Done と答えて [7] が残る場合を排除する。現ホストのファイル用 `clear` は removeFile の失敗を無視しており、この食い違いが実際に起こり得る。模型のまま使うなら削除を確認できないときはループ側で異常終了し、道具の番号を返さない。道具に回復を任せるなら Discard の Failed と残存内容、再試行または清掃失敗を伝える番号が要る |

従って main で表を実ファイルにも無条件で掲げるのは避けたい。特に削除成功を確認することはホスト側の未解決事項。ここで証明したのは明記された `act` の選択についてである。

## 証明の組み立て

* **0**　`trace` は `play` の歩数について帰納し、Good とともに「Well、読み済みと残りをつなぐと元の全入力、whole が1なら残りは Last」を保つ。停止時点は `ends` が与える。そこでは Going、Same、Either が消え、Placed から出力と番号が同時に決まる。直接の Copy は1片2歩と最後の2歩。Flows の恒等変換にはさらに `Write(End)` が1回あり、ここでも故障し得るので同じ遷移とは扱わなかった。
* **4**　旧 [Normal](scripts/world-record/old/Normal.yuta) から比較に必要な部分を移した。正常な履歴では、同じ入力を渡した二履歴の差は成功した非 Read の列。`waiting` で次の Read を取り出して残りの片について帰納し、EOF 後は Strict の成功履歴から `rewind` で停止歩数を戻す。正常な Discard は1での停止を強いるので成功履歴と矛盾。故障後は Discard を一度頼むか、すでに停止している。変換は Copy 用の Wanted と依頼の Strict に対するもの。
* **1**　書き込み待ちでは `Holds` の出力にこれから書く分も含める。最後の書き込みの成功時に一度だけ `whole` を使い、設置できる内容と番号を得る。読み取りから正常に進めば1片2歩と最後の3歩。
* **2**　`Totals.slide` が先頭1バイトによる加算を後続の集計の後へ移す。`total` は既読部分の語中フラグを引数にして3つの再帰と一致させる。数は U64 の範囲で循環する。[Digits](scripts/world-record/Digits.yuta) の `Equivalent.same` は元の `Decimal.show(x,end)` との全引数での一致。十進表現自体の正しさは含まない。
* **3**　`Future` は任意の後続バイト列について、すでに出した分と残りの出力、そして番号が仕様に合うこと。`scan` は逆順の未完行を残りの先頭行に結び、末尾に余分な空行を作らない。`reversed` は一致箇所を切り出し、両方を逆順にしても一致があることを双方向に示す。`pushRead` と `flushed` により任意の切れ目で出力を取り出せる。比較は両者のバイト判定が同じことまでで、外部コマンドの全仕様とは比較していない。

## 検査器の小さい再現例

以下は通常の再検査から外した。処理系は変更していない。ルートから各行を順番に実行する。

```sh
export LEAN_NUM_THREADS=2
d=research/scripts/world-record
y=.lake/build/bin/yuta
set -- Examples/Word/Word.yuta Examples/Word/Bytes.yuta
timeout 60 "$y" "$@" Examples/Tool/Decimal.yuta "$d/repro/Original.yuta" Examples/Count/Count.yuta "$d/WcWanted.yuta" "$d/repro/Render.yuta"
timeout 60 "$y" "$@" Examples/Outside/System.yuta Examples/Outside/Tool.yuta Examples/Outside/World.yuta Examples/Copy/Wanted.yuta "$d/FromStrict.yuta" Examples/Outside/Careful.yuta "$d/StrictCopy.yuta" "$d/repro/Index.yuta"
```

1. [Render](scripts/world-record/repro/Render.yuta) は Count の等式で書き換えて3つの show を照合するだけだが、[元の実装](scripts/world-record/repro/Original.yuta)で60秒を超えた。上限の20を入力について場合分けする `limit(x)` にすると、未知の入力に対する早過ぎる展開を避けられた。実際に使う実装では同値性も同じ検査に含めた。
2. [Index](scripts/world-record/repro/Index.yuta) は Strict の InPlace 分岐を `refl` で閉じようとすると、文脈には `Files(b,1,End,b,Well)` が見えるのに目標は `t == b` で残り拒否される。通った `FromStrictSafe.placed` はファイル全体を変数のまま受け、target と read を射影してから比べた。

