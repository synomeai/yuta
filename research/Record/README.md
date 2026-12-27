# `Careful` を、起きたことの記録で言う

`careful-record.bundle` の `exp/careful-record`(main 0f47e5f の上に exp/outside を合わせたもの)。説明は `docs/surface/outside.md`。
前の `Once.yuta`、`WcOnce.yuta` と、1つ上の README の依頼1から3と5は、これに置き換える。依頼4(`put` と `get`)はそのまま。

変えた所は `Examples/Outside/World.yuta`(`Files` に具合 `went`、読み終えた後に片が届けば `whole` は 0)、`Careful.yuta`、`Copy/Wanted.yuta`(新しい)、`Copy/Copy.yuta`(`Good` を合わせた)、`Copy/Safe.yuta`(穴)。`turn` と `next` は変えていない。

## Codex への依頼(反例探しが先)

`?` を証明で埋める。`Good` と `Holds` の形は変えてよい。約束の文(`World`、`Careful`、`Flow` の法則、`Wanted`)を変えたくなったら知らせてほしい。検査は `Examples` で。

    B="Word/Word.yuta Word/Bytes.yuta Outside/System.yuta Outside/Tool.yuta Outside/World.yuta"
    yuta $B Copy/Wanted.yuta Outside/Careful.yuta Copy/Copy.yuta Copy/Safe.yuta                      # 0
    yuta $B Copy/Wanted.yuta Outside/Careful.yuta Flow.yuta                                         # 1
    yuta $B Tool/Decimal.yuta Digits.yuta Count/Count.yuta WcWanted.yuta Outside/Careful.yuta Flow.yuta WcFlow.yuta   # 2
    yuta $B GrepWanted.yuta Outside/Careful.yuta Flow.yuta GrepFlow.yuta                            # 3
    yuta $B Copy/Wanted.yuta FromStrict.yuta Outside/Careful.yuta                                   # 4

0. `Promises.finishes` と `Copy` の4つ。`finishes` は `Careful` の法則だけから1度で示す。要るのは、`play` の間は `Well` のまま、読んだものと残りの片をつなぐと `all(p)`、`whole` が 1 なら残りはない、の3つと見ている。
1. `Flow.yuta`: 片ごとに読み、決まった分を書き、終わりに残りを書く道具は、どれも `Careful`。写し、wc、grep はどれもこの形で、前の `Once` は途中で何も書かない場合である。
2. `WcFlow.yuta`: wc は `Flow`。`Wanted` は、行、語の始まり、大きさを別々の簡単な再帰で書く。
3. `GrepFlow.yuta`: grep は `Flow`。`Wanted` は、行に分けて、ある行だけを並べる。入力がどこで切れても同じことが要点。
4. `FromStrict.yuta`: Strict を満たす道具は、新しい約束も満たす。

## 試したこと(証明ではない)

- `smoke/try.py`: 選択の列を4歩まで総当たりし、止まったときの表、`ends`(3歩までのどの列の後でも)、`finishes` を見た。
  `Copy`、`Hasty`(全部読んでから書き、読めなければすぐ止まる)、`Again`(失敗しても終わるまでやり直す)は通った。
  `Swap`、`Other`、`Vague`、`Dirty`、`Stall`、`Gate`、`Blank`、`Erase` と、何もしない道具は、どれも落ちた。
  Strict の `allowed` には、`Hasty` も `Again` も合わない(失敗の次が Discard ではない)。
- `smoke/flowtry.py`: 無作為に切った305個の入力で、`WcFlow` と `GrepFlow` の答え、`Wanted` の答え、本物(grep)か Python の数え方が一致した。
  wc の数の書き方だけは、試験では8バイトのまま書く部品に替えた。
- 本物のファイルの125回は、証明の穴がある間は `host` が断るので、法則を外した `Careful` で走らせて一致した。

## 具合を決めるのは外の世界だけ

`Went` は `Files` の欄で、書き換えるのは `World.act` だけ、初めの `Well` は `Careful.begin` が置く。道具の `next` は `Reply` しか受け取らず、`turn` は `Turn` しか返さない。
どちらも `Careful` の中の決まった定義なので、道具は差し替えられない。
`Wanted` は使う側が渡す。道具が自分の `Wanted` を持ち込むと、同じ名前が2つになって断られる。使う側が渡し忘れて道具のものだけがあると、通ってしまう。

## 見つかったこと

- `Wanted` に `show` を3つ重ねた式を直接書くと、`Careful` の検査が60秒で終わらない(前の `show.yuta` と同じ遅さ)。`show` を `Spec Digits` の後ろに置くと0.6秒になった。
  このため、wc の約束は「行と語と大きさを `show` で書いたもの」までで、`show` が正しい十進の字を書くことは含まない。
- `Wanted` を `Spec` にして `Impl` で埋める形も試した。ほかの部品の証明からは中身が見えないので(仕様どおり)、`Copy` の `makes(arg, read) == read` が示せない。閉じた Library にした。
- 言語への要望: 同じ短い名前が2つの部品にあると、使う側でなく、関係のない法則の所で断られる(`Wanted.starts` と `Careful.starts`)。
