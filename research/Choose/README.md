# `use Queue = Chain;` で実装を1つ指定する(途中、2026-12-27)

枝 `exp/choose` fc721c0d2、main 3636a8475 の上(`choose.bundle`)。**途中で止めた。** 試験は走らせていない。main に入れない。

## 形

写しも別名も使わない。検査の前に、選ばなかった実装の部品を外し、残りを今の `build` に渡すだけ(`Yuta/Surface/Choose.lean`)。外した後は実装が1つのプログラムなので、選び方の誤りで間違った証明が通ることはない。

## 規則

- 1つのプログラムで、1つの Spec に実装は1つ。指定はプログラム全体に効く。違う指定が2つあれば、両方の場所を示して断る。
- 使う側から見ると `use Queue;` と同じで、中身は見えない。
- ほかの Spec の Impl が `use Chain;` と書くのも、`Chain` の指定とみなす。
- 効くのは、プログラムに入った部品の指定だけ。選ばれなかった実装の中の指定は、その実装を検査するときだけ効く。
- 指定がなく候補が複数なら、検査は通し、その Spec を使う関数の `run` は候補を並べて断る。
- 選ばれなかった実装は、それぞれ別のプログラムとして検査する。埋め忘れは、組ごとに足りない穴を並べて断る。
- 後で別名を足すときは、`use Queue = Chain;` を「別名のない `Queue` はプログラム全体で `Chain`」と決めたままにする。別名は写しを足すだけなので、意味は変わらない見込み(未確認)。

## 書いたもの

構文(`Pick`、Parse、Print)、`load` が残った指定を断ること、`Choose.lean` の `choose`、`unready`、`decided`。

## 残り

1. `Main.lean` の `check`、`run`、`fill`、`compare`、`exchange` と、`Tests/Host/Outside.lean` から `Choose` を呼ぶ。今は、どのコマンドも指定を断る。
2. yuta で書いた構文解析の文法(`Examples/Parser/Yuta.yuta` の `Items`、`Syntax` の `Using`、`YutaAction`、`sets.py` で表を作り直す)と `Tests/OneParser.lean`。
3. 試験(`exp/many` の `Tests/many.py` の後半が使える)、`Tests/one.py` の1か所、`docs/language.md`。
4. main との比較、`exp/many` で同じ意味のプログラムとの比較。
5. Codex に渡す文。候補: 選ぶものがなければ何も変えない、結果に1つの穴を2回埋める部品がない、ファイルの順によらない、使う側の検査は選んだ実装によらない、どの部品も必ずどこかで検査される、それぞれ検査した実装に指定を替えてもつなげる(これは反例がありそう。つなぐ時の循環)。
