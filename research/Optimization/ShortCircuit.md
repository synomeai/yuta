# yuta run で再帰結果が要らないとき

対象はすべての宣言に本体があるプログラム。入力の検査と結果の表示は今までどおり行う。
[Link](../../Yuta/Surface/Link.lean) から [ShortCircuit](../../Yuta/Surface/ShortCircuit.lean) を呼ぶ。
宣言が開いている場合の正規化、検査、fill、WebAssembly は変えていない。

枝にフィールドを渡した直後、次に渡す再帰結果を無視できるか調べる。
引数以外のスロット、欄のない構成子、消去済みの値を返すときだけ、再帰呼び出しを省いて absent を渡す。
引数自身を返すときは計算が必要。関数を返すときも引数を後で読む可能性があるため、必ず計算する。
フィールドと再帰フラグは同時に走査し、zip の中間リストを作らない。

[ShortCircuitSound](../../Yuta/Surface/ShortCircuitSound.lean) の load_keeps は、同じ深さで従来の評価が成功したなら新しい評価も同じ値を返すことを示す。
load_agrees は深さが異なっても両方の成功結果が等しいことを示す。従来なら深さ不足で失敗した入力が成功することはある。
[Kernel.shortView_safe](../../Yuta/Surface/Witness.lean) でこの結果と従来の停止性・表示の証明をつないだ。
値の表現やヒープ上の一意性については新しい仮定を設けていない。

## 再現

```sh
lake build -q yuta Yuta.Surface.Witness Tests.ShortCircuit
python3 Tests/run.py ShortCircuit
lake env lean --run Tests/ShortCircuit.lean bench
n=Z
for i in $(seq 1 18); do n="S($n)"; done
time .lake/build/bin/yuta run research/Optimization/TreeWalk.yuta -- test "$n"
```

[TreeWalk.yuta](TreeWalk.yuta) は同じ部分木を左右に持つ木を作り、根に Hit を置く。出力は Yes。
7d0ecdaa の変更前と変更後を交互に5回ずつ実行した。プロセス起動、ソースの検査、実行、表示を含む経過時間の中央値。

| 木の深さ | 変更前 | 変更後 |
|---:|---:|---:|
| 5 | 17.46 ms | 16.09 ms |
| 15 | 45.97 ms | 16.58 ms |
| 18 | 323.02 ms | 16.21 ms |

共有した部分木を何度も訪れていた入力であり、一般的な高速化率ではない。
[回帰試験](../../Tests/ShortCircuit.lean) では先頭で見つかる場合、末尾で見つかる場合、見つからない場合、戻り値の関数が再帰結果を後で読む場合を検査する。
