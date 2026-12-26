# UK-H8　貸し出し管理を .yuta だけで書く

> この文書で使うコマンド(`yuta-old`、`yuta-gen`)とファイルの一部は、以前の構文と一緒に 2026-12-25 に外した。タグ `archive/yuta-old` で読める。[外したものと代わり](../history/removed-commands.md)

2026-12-25。`main` の d6b6f9c で試した。この版の `verify` と `exchange` は、旧核と UK の両方の検査を通す。Lean の変更は0行。

**判定は条件付き。** 約束、作りの違う2つの部品、証明を `.yuta` だけで書き、交換と不正な部品の拒否まで確かめた。ただし「どの本を、誰に」を並べた操作の履歴をそのまま書けず、本の種類を操作の名前に埋め込んだ。

## 書いたもの

本は Novel と Atlas の2冊、会員は Ann、Bob、Cy の3人。`run` は操作の履歴を受け取り、閉館時の借り主と、全操作への応答を返す。

| ファイル | 行数 | 内容 |
|---|---:|---|
| Spec.yuta(`Examples/Lending/Spec.yuta`) | 41 | 操作、応答、2つの法則 |
| Promise.yuta(`Examples/Lending/Promise.yuta`) | 31 | 「返すまで」の定義と、部品によらない補題 |
| Slots.yuta(`Examples/Lending/Slots.yuta`) | 41 | 本ごとに借り主を持つ部品 |
| SlotsProof.yuta(`Examples/Lending/SlotsProof.yuta`) | 5 | その証明 |
| Slips.yuta(`Examples/Lending/Slips.yuta`) | 129 | 貸し出し票を束ね、本の票を探して抜く部品 |
| SlipsProof.yuta(`Examples/Lending/SlipsProof.yuta`) | 53 | その証明。票は1冊に1枚までという関係を含む |

| 法則 | 内容 |
|---|---|
| `history` | 任意の履歴で、`run` の結果が Spec の `desk` と一致する |
| `untilReturned` | Novel の貸し出しを頼んだ後、Novel の返却以外の操作が何回続いても、次の Novel の貸し出しは `Busy` になる |

`untilReturned` を書いたのは Novel だけ。Atlas の動作は `history` で定まるが、同じ形の法則は書いていない。Slips の票の束は Spec に現れない。

## 結果

再現は `lake build yuta-old` の後に `python3 Tests/lending.py`。

| 基準 | 結果 |
|---|---|
| (a) `.yuta` だけで `verify` と `exchange` に合格 | 両方向で合格。長さ3までの6種類の操作の履歴259件で、独立に書いた模型とも一致 |
| (b) 約束を破る部品を拒否 | 5件とも拒否。4件は `check` を通るが法則で止まり、模型と違う結果を返すことも確認。残る1件は借り主を失うため型検査で止まる |
| (c) 直す証明は関係する所だけ | Spec と Promise は0行。`untilReturned` の証明は両部品で同じ文。直すのは `history` の証明。Slips の内部関数の改名と分割では、証明は0行 |

## 足りない機能

**再帰する型は、自分自身と1種類の型引数しか欄に持てない。** 次の宣言が通らない。

```yuta
inductive Script { Open; Lend(Script,Book,Member); Return(Script,Book); }
```

再現例(`Examples/Lending/Failures/NaturalSlots.yuta`) の表示は `unknown type Script`。本当の原因を示していない。2つの型引数は `expected zero or one distinct type parameter`、`Script(Op)` の Op を `Lend(Book,Member)` のような型にすると `expected a closed, nullary parameter type` になる。制限は `YutaLang/Rows.lean` の `declare`、`declareIn`、`resolveType` にあり、核の規則ではない。Spec の `data` では、`data(Ops,Opened,Lending(Ops,Slot,Member))` のように2種類の欄を持つ再帰型が検査に通る。

回避策は2つ確かめた。どちらも元の約束より狭いか、使い方が変わる。

| 回避策 | 残る制限 |
|---|---|
| `LendNovel`、`LendAtlas` のように本ごとの操作を作る | 本を増やすたびに Spec、部品、証明を書き足す |
| 棚の上で「次の本」「前の本」と動き、今の本を貸す(Shelf(`Examples/Lending/Variants/ShelfSpec.yuta`)) | 冊数に上限はないが、番号で本を指定できない。確かめたのは1つの部品と `history` だけ |

会員を番号にして人数の上限をなくす版(Members(`Examples/Lending/Variants/MembersSpec.yuta`))は、Slots で両方の法則が通った。

ほかに次の不足がある。どれも回避できた。

| 書こうとしたもの | 結果 | 回避 |
|---|---|---|
| 引数が2つの関数 | `expected: )` | 引数をまとめる型を作る。Slips の行数が増えた主な原因 |
| `fold` の枝で、再帰の結果をさらに場合分け | `duplicate branch` | 補助関数に分ける |
| 証明だけで使う型 | Proof に型を宣言する構文がない。部品の側に宣言しても、公開関数から使われない型は `unknown or ambiguous symbol` になる | 会員の型を、票の順番を表す印に流用した |
| 部品の内部関数に、Spec の関数と同じ名前を付ける | `duplicate symbol` | 改名する |
| コメント | `expected: }` | 書けない |

## 初めての人がつまずく所

この試行は、処理系の Lean のコードを読める者が行った。知らない人が書き切れることの確認にはなっていない。

1. **証明の書き方の説明がない。** `splitOn`、`inductionOn`、`eachCase`、`existsOf`、`takeArg` は、`docs/` と README のどこにも出てこない。使い方は `research/UKModel/Steps.lean` を読んで調べた。
2. **証明の失敗の表示が読めない。** 返却を忘れる部品では、核の内部の項が567行表示された。反例となる履歴も、食い違った操作も出ない。場合分けを手で書いた証明では、失敗した枝の番号が先頭に出る。
3. **借り主を失う間違いの表示が `YutaCheck.Fault.budget`。** 名前は予算不足に見えるが、値の使い忘れか二重使用を指す。
4. **括弧を数える作業が重い。** Slips の証明は括弧が20段ほど重なり、数え間違いの表示は文字の位置だけだった。閉じ括弧はスクリプトで補った。

## 次に確かめること

再帰する型の欄に複数の型を許す変更は、`Rows` の宣言処理と、UK への変換の両方に関わる。移行の段2で `Rows` から構文を切り出すときに、一緒に扱える。その後、`Failures/` の Spec がそのまま通るかで判定する。
