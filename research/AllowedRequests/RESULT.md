| 約束 | Spec に記述 | 証明 | 誤実装を拒否（実際 → 必須） |
|---|---|---|---|
| 1 成功前に読まない | ○ | ○ loads | ○ Early　確認失敗後に Load(Ann) → Denied |
| 2 本人だけ読む | ○ | ○ loads | ○ Cross　Ann で Bob を指定、Load(Bob) → Denied |
| 3 他人の本文を返さない | ○ | ○ pages・private | ○ Leak　Bob の本文を Page(Ann, B(End)) → Denied |
| 4 正常なら本人の本文を返す | ○ | ○ success | ○ Silent　常に拒否、Denied → Page(Ann, B(End)) |

**証明行数**　`law` 宣言から閉じ括弧までで実装の適合 14 行（Proof.yuta 全体 17 行）、共通の帰結 99 行（Safety 34 ＋ Consequences 65）、閉じた反証 16 行（Counterexamples）。

```sh
.lake/build/bin/yuta run Examples/Notes/*.yuta -- demo Ann 'A(End)' 'OK(Ann)' Ann 'Note(Ann, B(End))'
# (Ask(Check(Ann, A(End))), (Say(Welcome(Ann)), (Ask(Load(Ann)), Say(Page(Ann, B(End))))))
.lake/build/bin/yuta Examples/Notes/Protocol.yuta research/AllowedRequests/wrong/Counterexamples.yuta
python3 research/AllowedRequests/check.py  # 全検査。各回60秒、RSS 1 GiB、2スレッド、直列
```

**一つの関係**　`Spec.yuta` の法則は `conversation(h): Allowed(h, serve(h))` だけ。閉じた `Protocol.yuta` の Initial と Step が各接頭辞の一手を一意に決める。入力は Login・Read・Hear の任意の有限列（右端が最新）。名前は Ann と Bob、合言葉と本文は任意長。再ログインで上書きし、失敗や順序違いで失効する。

`Signed(r,u)` は同名の確認成功後、本人の読み出し成功だけが続く履歴。Load と Page の双方からこの証拠を取り出せる。未要求・別人名義の本文を何か所変えても、以後の同じ入力で要求も返事も変わらない。本人に返した本文も次の入力からは出力に影響しない（`Earlier`）。正常系は任意の過去から本人の OK と本人名義の Note が届く場合の全4手を保証する。外が本人と偽って付けた名義や OK の真偽は観測できない。

**反例**　4件とも `Notes.conversation` に反する。2番目の命令で、任意の適合証明を与えると具体例から空の型 Never が出ることを検査した。各誤実装末尾の `necessary` は `forced` が導く必要条件で、4件とも `the law necessary is false`。Leak は読み出し先が正しくても、Bob の本文だけを A から B に変えると返事が変わる（`changes`）。

**書きにくさと要望**　手書きの `=>` の削減見込み順。

1. 構成子で分けて計算で閉じる枝を一括で証明できれば、`agrees` 4枝、`forget` 6枝、`success` 2枝の計12枝を省ける。`agrees` は同時 match と `_` で既に15末端から4枝に減らした。
2. 添字で唯一残る構成子の欄を let で取り出せれば、`loads` と `pages` の1枝ずつを省ける。
