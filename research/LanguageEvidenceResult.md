| 主張 | 判定 |
|---|---|
| typed | 通常実行の型検査には反例あり。証明内の型検査では未発見 |
| forced | 任意の known では反例あり。追加分と既知の対応が正しい場合は証明済み |
| more | 件数上限に届かない試験で反例未発見 |
| answer | 反例あり。旧版からの入力の取り違え |

[base](scripts/language-evidence/base.yuta) に [pick](scripts/language-evidence/pick.yuta) の最後の法則だけを足す。EVD は `weaker … is false at h = W(pick(A))`、fill は `needed`。MN は `undecided`、fill も不明。`pick(once x: B) { A }` は x を使わず、核が index としてのみ受理する。添字から通常の欄へそのまま移すと、[LanguageEvidenceCheck.lean](LanguageEvidenceCheck.lean) で値と法則適用の `Kernel.accepts` は共に false、`Env.constant .index` は共に true。W の欄に `index` を付けるか pick を `{ x }` にすると W と法則適用はいずれも true。[穴のない版](scripts/language-evidence/closed.yuta) でも同じ値が挙がり、`run` は値を返す law の使用を拒む。証明内では使えるため、この例で強弱が誤ったとは言えない。

EVD 9c1d2721 と MN の両方で [Means の例](LanguageCompareResult.md) が再現する。最初の仕様が要求し核が受理した `f(A) == A` を、A で偽と表示する。原因は実装を読み直した後の入力の差し替え。添字からの列挙が原因で強弱・同値を誤る例は未発見。

[LanguageEvidenceForced.lean](LanguageEvidenceForced.lean) の例では `r = var 0`、`i = A`、`xs = [A]` でも既存の `0 ↦ Z` を残す。任意の表での後半は証明できない。`forcedAdds` は置換結果から i に簡約できれば必ず成功し、新しい対応はどれも置換値の簡約先だと示す。`forcedComputed` は既存分にも同じ性質があれば全体に保つ。実際は空表に始まり、全添字を満たす同じ xs で順次使える。公理は指定の3つのみ。

[無作為試験](scripts/language-evidence/random_test.py)（種1227）。MN の列挙部を同じ受理済み環境に適用。16仕様 × 12型 × 深さ0〜3で、旧86項は全て残り、新474項は値と法則適用を核が受理した（延べ数、上の pick は別枠）。同じ変数の反復、前の欄を列挙し後の依存欄を添字から取る形、ghost・erase・index、相互参照型、関数、等式、依存対を含む。

別の32組では反例実装の応答を実行し、満たす側も核で検査。22組は `undecided` から `weaker`、10組は両方 `weaker`。fill の `needed` も同じ変化で、両版の出力64本を再検査できた。

```sh
mkdir -p .work
export LEAN_NUM_THREADS=2 LEAN_PATH="$PWD/.lake/build/lib/lean" TMPDIR="$PWD/.work"
python3 -B research/scripts/language-evidence/limit.py lean -j2 -M1250 research/LanguageEvidenceForced.lean
d=research/scripts/language-evidence
python3 -B "$d/limit.py" lean -j2 -M1250 --run research/LanguageEvidenceCheck.lean "$d/pick.yuta" "$d/closed.yuta"
python3 -B "$d/limit.py" .lake/build/bin/yuta run "$d/closed.yuta" -- S.check 'W(pick(A))'  # 拒否を確認
m=research/scripts/language-compare
for y in .lake/build/bin/yuta ../MN/.lake/build/bin/yuta; do
  python3 -B "$d/limit.py" "$y" compare "$d/base.yuta" -- "$d/pick.yuta"
  python3 -B "$d/limit.py" "$y" fill "$d/pick.yuta"
  python3 -B research/scripts/language-evidence/limit.py "$y" compare "$m/a.yuta" "$m/i.yuta" "$m/eq.yuta" -- "$m/b.yuta"
done
python3 -B "$d/random_test.py"
```

**取り込み**　EVD もそのままでは保留。実行用の値を保証するなら通常モードで検査が必要。証明で使える入力まで含めるなら、法則適用を証明モードで核に通し、実行できるという保証とは区別したい。
