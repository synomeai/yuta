| 約束 | Spec からの証明 | 誤実装の拒否 |
|---|---|---|
| 同じ履歴内で番号を再利用しない | ○ numbered・fresh | 発行する2手について証明 |
| 古い OK はログインを許さない | ○ stale | LateOK　1番の OK で2番を承認 |
| 古い Note を返さない | ○ stale・pages | LateNote　2番の本文で4番に返事 |
| 古い Failed で待機を消さない | ○ stale・stay | 確認中・読出中の実行も確認 |
| 成功前に読まない | ○ loads・Trace | Early　確認失敗後に読む |
| 本人だけ読む | ○ loads・Trace | Cross　Ann で Bob を読む |
| 他人の本文を返さない | ○ pages・private・later | Leak　Bob の本文を Ann 名義にする |
| 古い応答が何件挟まっても正常時は本人の本文を返す | ○ success | Silent　何も要求しない |

**法則**　Spec の唯一の義務は `conversation(h): Allowed(h, serve(h))`。任意の有限履歴について、閉じた Protocol の Initial と Step が各手を決める。番号は Login と Read の通算位置（1始まり、拒否は欠番）。応答 Hear では進まない。

- `fresh` は先の Ask の履歴が後の Ask の直前までの履歴の接頭辞なら、両番号の比較が No と示す。`stale` は `equal(i,count(h)) == No` なら任意の a で `serve(More(h,Hear(i,a))) == Quiet(phase(serve(h)))` かつ番号不変。Quiet は要求も返事も出さない。
- `loads` は本人の Read と Member の証拠を、`pages` は同じ番号・名前・本文の Note と Loading の証拠を返す。過去の本文を任意に替えても続く同じ入力の出力は同じ。本人を読んでいなければ今の本文を替えても同じ。
- `success` は任意の過去から Login、同じ番号と名前の OK、本人の Read、同じ番号と名前の Note に対する4手を保証。各間の Gap は任意長で、確認後から Read までは重複も許す。正しい番号を偽った応答や名義の真偽、計算量は対象外。

**行数**　law 宣言から閉じ括弧まで。実装の適合16行、共通の証明196行（Safety 56、Consequences 54、Privacy 41、Success 45）、閉じた反証22行。誤実装6件は `forced` で各入力の必須出力を導き、どんな適合証明からも空の型 Never が出ることを検査。各 Impl の必要条件も6件とも false。

```sh
.lake/build/bin/yuta run Examples/Notes/*.yuta -- demo 'OK(Ann)' 'B(End)'
# Check 1 → Check 2 → Quiet(Checking(Ann)) → Welcome(Ann) → Load 3 → Page(Ann, B(End))
python3 research/scripts/world-requests/check.py
```

番号付きの例・実行12件・反証6件が合格。旧版のレビューは番号を導入する前の記録。

**統合検査**　`lake build Yuta yuta Tests`、round-trip、OneGenerate、one.py、spec_parts.py、OneLexer、one-parser が合格。spec_parts.py は直列で実行。one.py は既存の Parser/MachineProof が120秒を超えたため、再実行時だけ各呼び出しの上限を480秒にして全件通した。リポジトリの上限は変更していない。
