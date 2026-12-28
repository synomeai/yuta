# reached の反例（a15bd2a）

**(b) 検査済みの核は `Z`、ソースの評価は `S(Z)` なのに、照合が成功した。**
関数を返す例では `equal deep` 自体が `.ok (true, ...)` を返す。
`Tests.SourceGaps` と同じく、別のソースを検査済みの核と照合した。
差し替えたソース単体の `build` は失敗する。通常のビルドで誤訳を生成したという結果ではない。

**(a) 正しいプログラムでも `sure = false` が出る。** `Higher.yuta` は
`yuta-main` と `yuta-recorded` の両方で `checked`。読めない本体を一律に断ると、この入力が通らなくなる。

## (b) の再現

`ReachedGap.lean` の `program true "Z"` を parse、build し、元の `everything` の成功を確認する。
次に `test` の `fn(u) { Z }` だけを以下の本体に差し替えたソースを読む。
`observe(): N { test()(Z) }` で両者を観測する。

```yuta
data N { Z; S(N); }
data V {}
fn boom(h: N -> V): V { h(Z) }
fn test(): N -> N {
  fn(u) {
    rewrite match boom(fn(x) {
      match x {
        Z => boom(fn(y) { match y { Z => Z; S(j) => Z; } });
        S(k) => boom(fn(y) { match y { Z => Z; S(j) => Z; } });
      }
    }) {};
    S(Z)
  }
}
fn observe(): N { test()(Z) }
```

| test の結果 | boom の段数 | check | enter | everything |
|---|---:|---|---|---|
| N | 1 | wrong | 拒否 | 拒否 |
| N | 2 | never [true] | 成功 | 成功 |
| N → N | 1 | wrong | 拒否 | 拒否 |
| N → N | 2 | ok [true] | 成功 | 成功 |

全4件で `Surface.run` は `Z`、`Meaning.evalAt` は `S(Z)`。
1段の対照例は `boom(fn(y) { ... })` を直接空の match に渡した。
N を返す版は外側の `fn(u)` を取り除き、`observe` が `test()` を呼ぶ。

### どこで条件が失われるか

1. 内側の `fn(y)` は N → V を期待されるが N を返す。型を確かめられなくても
   `lambda` が `later false` で名前を返すため、内側の `boom(...)` は V 型の式として読める。
2. 外側の `fn(x)` は x の形を要求する。`inAll` の各枝で読み終わった時点では、
   内側に `sure = false` の名前がある。`everywhere` は成功時に開始状態を返し、
   `inAll` が見ているのは成功の有無だけなので、外側に `sure = true` が付く。
   実測では、空の match の直前が `[true]`、その関数を `called` で Z に適用すると
   `[false, true]` になる（新しい順）。
3. 空の match は `armsOf` の空リストの枝で型 V を見るだけで `unreachable` に進む。
   `reached` による再適用が起きず、見えている `[true]` だけで `never` になる。
   関数を返す版では `equal.holds` 内の `everywhere` がこれを成功とする。
   ソース評価の rewrite は証明を評価せず `S(Z)` を返す。

定数番号の衝突は不要である。修正候補は、型の保証に使う `inAll` の各成功葉で、
状態を捨てる**前**に、その葉で仮定した待機関数にも保証を求めること。
少なくとも `discard` 後の待ちリストに未保証の関数があれば、親を保証済みにしない。
また `open_` で枝が消える経路についても、その場合分けの根拠が未保証の値に依存しないことが必要。
これは修正案で、十分性は未検証。

## (a) の再現

`Higher.yuta` では `at0` は Z だけで外側を呼ぶ。S の枝では、引数の関数 h に
`fn(z)` を渡した結果を match する。未知の h による呼び出しには待機名が残り、
`openUp` がこの場合分けを断る。`check` の終了状態は `ok [false]` で、
プログラム全体の `everything` は成功する。正しい入力1件と上の差し替え4件を調べた。

## 実行と範囲

```sh
export LEAN_NUM_THREADS=1
lake build Tests.SourceGaps
lake env lean research/Right/ReachedGap.lean
lake env lean --run Tests/SourceGaps.lean
../four/yuta-main research/scripts/meaning-reread/Higher.yuta
../four/yuta-recorded research/scripts/meaning-reread/Higher.yuta
```

上記は成功。既存の SourceGaps は全項目が期待どおり。新規の再現は計算による検査で、
定理や公理を追加していない。(b) で停止する指定に従い、添字・矛盾した文脈・番号の再利用・
二度の呼び出しの網羅探索、無作為試験、4本の再試験、全体ビルドと証明作業は行っていない。
現ブランチでの成果物は本ファイル、`ReachedGap.lean`、`Higher.yuta` の3点。
