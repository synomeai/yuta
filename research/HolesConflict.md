# 矛盾した仕様は埋められない、の証明

担当は Codex。先に反例を探し、見つからなかったものだけ証明する。見立ては未検証。主張が間違っていたら黙って直さず、反例として報告する。

## 何を示すか

`yuta SPEC --fill` は、仕様の穴の文脈 `Γ` から `Γ ⊢ t : Never`(`Never` は構築子のない族)を見つけると「この仕様を満たすものはない」と表示する。`t` は核の検査を通っている。表示した文が正しいと言うには、次の2つが要る(`HolesConflictClaims.lean`)。

1. `Filling.term`: 穴を残して受理された項は、穴を1つずつ埋めた後も受理される。`Built.fill` と `TermOK.fill` を `Filling` の段数で繰り返すだけのはず。
2. `Filling.conflict`: 全部埋めた文脈 `js` では、1 と `Built.consistent` から矛盾が出る。

新しい理論は要らない見込み。穴の種類(型、関数、法則)では場合分けしない。

## 反例の探し方

- `Filling.step` の `ItemOK` の前提が、`yuta` が実装を受理する条件より強くないか。強ければ、受理される実装が `Filling` に入らず、定理が表示の根拠にならない。
- 名前の付け替えと、部品が足す補助の宣言(`late` の途中に入る項目)が `Filling` で表せるか。表せなければ `Linked`(`Tables.lean`)で同じ主張を書き直す案を出す。

## 始め方

- 出発点は main の `924c9ea1`。言語の側の変更には依存しない。別の worktree、ブランチ `exp/conflict-proof`。push と `git add -A` は使わない。
- `lake env lean HolesConflictClaims.lean` は `sorry` の警告2つだけで通ることを確かめてある。
- 置き場所の案は `Yuta/Kernel/OneContext/Module.lean` の `Built.consistent` の後。
