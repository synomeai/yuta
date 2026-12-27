前 `s: use it exactly once here`

後（両方通る場合） `a value computed from s goes to parameter r, which may be used many times. Use 'match' on the value first or declare r 'once'.`

核の拒否が使用回数によるときだけ、穴の元の式と名前を読み直す。出現が 1 回で、核が渡す値での使用を 1 回と数え、渡し先が再利用可能なときに限る。修正案は別の状態で試す。

旧版でも、例に `data Rest { End; Held(Rest, Page); }` と `start`、`put` を補うと、`match save(s)` は通るが、再帰する `load` の仮引数に `once` を付けるだけでは `Held` の枝で `sharing requires evidence` になる。この場合は `match` だけを示す。

`lake build Yuta yuta Tests`（655 項目）と `Tests/diagnostics.py` は成功。`Tests/one.py` は追加例を通過後、既存の Parser/Descent と YutaAction の組で 120 秒を超えた。全試験・旧版比較は確認中。

途中経過　旧版との比較 342 件で合否差 0 件、出力差 0 件。
