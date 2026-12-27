前　`s: use it exactly once here`

後　`a value computed from s goes to parameter r, which may be used many times. Use 'match' on the value first.`

## 文面の変わった14件（無記名は diagnostics.py）

| 例 | 前 | 後 |
| --- | --- | --- |
| one.py・go（再帰版） | `s: use it exactly once here` | `a value computed from s goes to parameter r, which may be used many times. Use 'match' on the value first.` |
| one.py・go（let 経由） | `s: use it exactly once here` | `a value computed from s goes to 'let' binding r, which may be used many times. Use 'match' on the value first.` |
| go（非再帰版） | `s: use it exactly once here` | `a value computed from s goes to parameter r, which may be used many times. Use 'match' on the value first or declare r 'once'.` |
| via | `s: use it exactly once here` | `a value computed from s goes to 'let' binding r, which may be used many times. Use 'match' on the value first.` |
| local | `s: use it exactly once here` | `a value computed from s goes to 'let' binding r, which may be used many times. Use 'match' on the value first or declare r 'once'.` |
| anon | `state: use it exactly once here` | `a value computed from state goes to an argument, which may be used many times. Use 'match' on the value first.` |
| box | `s: use it exactly once here` | `a value computed from s goes to a field, which may be used many times. Use 'match' on the value first.` |
| named | `s: use it exactly once here` | `a value computed from s goes to field item, which may be used many times. Use 'match' on the value first.` |
| pair | `s: use it exactly once here` | `a value computed from s goes to a field, which may be used many times. Use 'match' on the value first.` |
| apply（無名） | `s: use it exactly once here` | `a value computed from s goes to an argument, which may be used many times. Use 'match' on the value first.` |
| apply（v） | `s: use it exactly once here` | `a value computed from s goes to parameter v, which may be used many times. Use 'match' on the value first.` |
| applyOnce | `g: use it exactly once here` | `a value computed from g goes to parameter f, which may be used many times. Declare f 'once'.` |
| dup | `s: use it exactly once here` | `a value computed from s goes to parameter x, which may be used many times. Use 'match' on the value first.` |
| closed | `g: use it exactly once here` | `a value computed from g goes to parameter f, which may be used many times.` |

核の使用回数による拒否で、穴が使う変数が元の式に1回現れ、渡す値での使用も1回、渡し先が再利用可能なときだけ表示を変えた。核、使用回数の計算、合否、未使用・二重使用の文は変更なし。

修正案は別の状態でその部分を検査した。例を補った `Restore` では旧版も `load(once r: Rest)` だけでは再帰の `Held` 枝で `sharing requires evidence` となるので `match` だけを示す。非再帰版では両案が通る。

## 検査

- `lake build Yuta yuta Tests` は655項目成功。`python3 Tests/run.py one.py diagnostics.py one_limits.py` は直列で3/3成功。前回時間切れの Parser/YutaAction は実行時のみ上限を120秒から600秒に延長し、両方式とも43秒以内に完了。
- `../MN/.lake/build/bin/yuta` との合否差は、対象3試験の使用回数関連56件と中断前の比較494件で計0件。出力差は上の追加例だけ。
- 中断前に `one-parser`、`codegen.py`、`source-meaning holes 4000`、`one-link long`、`search.py` が成功。`conflict.py` は途中で中断。全試験は再実行せず、Examples 全件の独立比較も未実施。
- 未実行の15項目は `OneLexer`、`OneReread`、`source-meaning 4000`、`qualified`、`outside`、`long`、`tools`、`spec_parts`、`pieces`、`SourceGaps`、`OneGenerate`、`lex_search`、`ecosystem`、`round-trip`、`layers`。
