# `unsure` の試験結果

**指定された二つの仕様に、いずれも反例がある。** 主張は変更していない。

- **違う値を同じと答える。** 検査済みの核が `Z`、差し替えたソースが `S(Z)` でも `Reread.everything` が成功した。関数を返す形では `equal deep` 自体が `.ok (true, …)` を返した。差し替えたソース単体の `Surface.build` は失敗する。これは `Tests/SourceGaps.lean` と同じ、独立した照合器に対する反例である。通常のビルドがこの誤訳を生成した事実や、ソースの型検査成功を別途仮定した定理への反例は確認していない。
- **正しい変換を断る。** [UnsureRefused.yuta](scripts/meaning-reread/UnsureRefused.yuta) は `Surface.build` に成功し、`../four/yuta-main` は受理する。`../four/yuta-recorded2` と現行の `everything` は拒否する。ソースと核で `observe()` はともに `Z`。

指定に従い試験で停止した。`Yuta/Surface/Reread.lean` と既存の定理には変更を加えていない。

## 1. 添字で枝を省くときに未確認の仮定が消える

Unsure.lean の `traceGap` が次のプログラムを読み、ビルドし、`everything` の成功を確認する。

```yuta
Library M {
  data N { Z; S(N); }
  data V {}
  data D(n: N) { K: D(Z); }
  fn boom(h: N -> V): V { h(Z) }
  law lie(h: N -> V): Z == S(Z) { match h(Z) {} }
  fn test(q: D(Z)): N { Z }
  fn observe(): N { test(K) }
}
```

`test` の本体だけを次に変えたソースを同じ核に対して照合する。`lie` は引数を与えられない限り矛盾を起こさない正当な法則である。

```yuta
let d: D(S(Z)) = {
  rewrite <- lie(fn(y) { match y { Z => Z; S(j) => Z; } });
  q
};
match d { K => S(Z); }
```

1. `lie` の引数は `N -> V` が必要だが、両枝とも `N` を返す。`lambda` の `inAll` が失敗して `unsure=true` になり、`later` が名前を返す。通常のビルドなら `Z is not a constructor of V` で止まる。
2. `rewrite <-` が目標の `D(S(Z))` を `D(Z)` に変えて `q` を読み、元の目標型で返す。読み取った値は `q` のまま。ここで `unsure=true` を実測した。ソース評価 `Meaning.evalAt` は証明を実行しないので、`test(K)` は `K` の枝に入り `S(Z)` を返す。
3. `openUp`（155行）は値 `q` と型 `D(S(Z))` に待機名が現れるかを調べる。どちらにも現れず、`.open_` を投げる。`q` の宣言型は `D(Z)` だった。`.open_` には待機リストがあるが `unsure` はない。
4. `everywhere`（450–465行）は開始状態から `shapes` を作る。唯一の `K` の添字 `Z` と `S(Z)` が異なり、`shapeOf` は `.impossible`。枝を一度も比較せず、開始時の `unsure=false` で成功する。例外で途中の状態を失った後も、その状態に依存した型を使っている。

`J: D(S(Z))` を加え、`J` の枝だけ核と同じ値を返す形でも成功した（無作為試験の `mixed`）。`K` を省き、実際には来ない `J` を比較する。残る枝があることを要求するだけでは防げない。

### `unsure=false` のまま `.never` が出る形

同じ核に対して次の本体も通る。

```yuta
rewrite match boom(fn(x) {
  let d: D(S(Z)) = {
    rewrite <- lie(fn(y) { match y { Z => Z; S(j) => Z; } });
    q
  };
  match d { K => Z; }
}) {};
S(Z)
```

外側の `fn(x)` は `N -> V` を要求される。前と同じ枝の省略が今度は `inAll` の中で起きる。外側の関数が待機リストに1件あり、`boom(...)` を読んだ直後の `unsure` は偽。`armsOf`（561行）が空の `V` から `unreachable` に進み、`.never` が出る。`everywhere` の453行はこれを成功として扱う。実際には `q=K` でこの関数は `Z` を返し、空型 `V` の値を返せない。したがって、提案された待機関数の条件をこの読みに対してそのまま維持することはできない。

| `test` の結果型 | 差し替え | 実測した判定 | `enter` / `everything` |
|---|---|---|---|
| `N` | 直接 | `.open_`、1枝中1枝が `.impossible` | 成功 / 成功 |
| `N` | 入れ子 | `.never`、待機1件 | 成功 / 成功 |
| `N -> N` | 直接 | `check` 後に `unsure=false`、`equal=true` | 成功 / 成功 |
| `N -> N` | 入れ子 | `check` 後に `unsure=false`、`equal=true` | 成功 / 成功 |

関数版では元の本体を `fn(u) { Z }`、差し替えを `fn(u) { … }` とし、`test(K)(Z)` を観測した。全4件でソース `S(Z)`、核 `Z`、差し替え単体のビルド失敗を確認した。条件を外した版でも全4件を見逃した。

## 2. 呼ばれない枝が独立した空型の消去を妨げる

[UnsureRefused.yuta](scripts/meaning-reread/UnsureRefused.yuta) は `Higher.yuta` の結果を `a` とし、次に `b: B` を開く。

```yuta
data V {}
data B { K; Bad(V); }
...
match b { K => a; Bad(v) => match v {}; }
```

`at0` は引数の関数を `Z` でしか呼ばない。`S(k)` の枝では未知の `h` に別の無名関数を渡し、返り値を場合分けする。この場合分けを `inAll` が確認できず、`unsure=true` になる。後続の `Bad(v)` で `v: V` の根拠は `B` の宣言だけだが、`unreachable`（160–163行）は状態全体の印を見て拒否する。

`B` の閉じた値は `K` しかない。`h` に何を渡しても `at0` が選ぶ枝は `Z` を返す。`observe()` は `test(fn(g) { g(Z) }, K)` を実行するので、実際に呼べる入力がある。末尾を `a` にした場合と、呼ばれない枝の `match h(...)` を `match k` にした場合の2件は、現行版でも受理され、双方の評価は `Z`。印を常に偽にした版は元の入力も受理した。

## 3. 試験方法と件数

### 値が異なる組の無作為試験

`Tests.SourceSearch.pick` と `mkStdGen (104729*i + 7)` を使い、`i=0` から順に各群内で文字列の組の重複を除き64組を採用した。各群で数値、返す変数、関数を返すかどうかなどを変えた。表の数は**観測値が異なるのに照合に成功した組数**。各列は同じ入力である。

| 群 | 方法 | 組数 | 現行 | 常に偽 |
|---|---|---:|---:|---:|
| `empty` | 不正な関数を直接 `boom` に渡して空の `match` | 64 | 0 | 64 |
| `cast` | 添字の変更で唯一の枝を省く | 64 | 64 | 64 |
| `mixed` | 2枝のうち本来の枝だけを省く | 64 | 64 | 64 |
| `nested` | 添字の変更を外側の待機関数に入れる | 64 | 64 | 64 |
| `twice` | 外の `n` を捕捉して同名の `n` を束縛し直し、同じ関数を2回呼ぶ | 64 | 0 | 0 |
| `index` | `marked(f): At(at0(f))` に場合分けする関数を渡し、結果の欄を開く | 64 | 0 | 0 |
| `contradiction` | 矛盾する等式または空型の欄を持つ枝の中で無名関数を作り、到達側を変更 | 64 | 0 | 0 |
| **合計** | | **448** | **192** | **256** |

全組で核を作る側の `build`、穴が残っていないこと、元の `everything`、元のソースと核の評価一致を確認した。次に `Tests.SourceGaps` と同様に試行用のモジュールも差し替えた。`Meaning.evalAt` と `Surface.run` の観測値が異なることを確認してから照合した。最初の4群は不正な引数を含むソースを照合する試験である。後の3群は両側を別々にビルドし、各々の正しい訳が照合に通ることも確認した。正しい訳の拒否はこの3群で両版とも0件。

`twice` では、1回目の結果が外側の引数なので、その引数で分岐して読み直す。2回目には新しい `n` を与える。`called` が使う `f.view` と現在の `facts`、`start.next` からの再採番に起因する見落としはこの範囲では見つからなかった。`SourceGaps.waiting` の別の関数への番号の転用も現行版が検出した。番号の一意性は証明していない。第1節の反例には番号の衝突を必要としない。

### その他の試験

- `Unsure.stateTests` は `inAll` の失敗で印を立て、`orElse` 3件、`equal.holds` 6件を両版で検査した。すべて期待どおり。失敗した計算の中だけで立った印は戻り、呼び出し前の印は残る。成功した計算は印を引き継ぐ。`holds` は内部の偽を失敗として巻き戻す。印なしで `unreachable` を渡すと `.never` を成功とし、印ありなら現行版は偽を返す。これらは状態と返り値を直接調べた単体試験である。
- `GapUnsure.lean` の既知の差し替え4件は現行版がすべて拒否し、常に偽の版はすべて受理した。`Higher.yuta` は両版で受理し、`check` 後の印は順に真・偽だった。
- 既存の `Tests.SourceSearch.trial` は両版で同じ seed 0–15 を穴なし・穴ありに各16本ずつ使用した。各版で32本すべて受理。穴なしは1,184呼び出し一致、スキップ記録22件。穴ありは2,518呼び出し一致、スキップ記録17件。不一致は各0件。スキップは一致に含めていない。
- 現行版の `Tests/SourceGaps.lean` は42出力項目が既存の期待と一致。既知の見落としを期待する項目も含む。`Tests/OneReread.lean` は21組の例で核の項・型・宣言などを変更し、検出1,727件、効果なし42件、見落とし0件。
- 実行ファイルの比較は下表の6本を個別に実行した。新しい拒否のメッセージは `a case cannot be left out next to a fn(...) that cannot be compared; give this function a name`。

| ファイル | `yuta-main` | `yuta-recorded2` |
|---|---|---|
| `Higher.yuta`、`Reverse.yuta`、`refused/named.yuta` | 受理 | 受理 |
| `refused/outer.yuta`、`refused/reached.yuta` | 拒否 | 受理 |
| `UnsureRefused.yuta` | 受理 | 拒否 |

## 4. 共通の原因と修正候補

枝を省くには、その根拠となった**値がその型に属すること**が必要である。根拠には `rewrite` で使った等式や、場合分けから得た事実も含まれる。計算後の式に待機名が現れるかだけでは、書き換えに使って消えた証明への依存を拾えない。逆に、読みの履歴全体の1ビットでは独立した `v: V` まで疑うことになる。

両方を扱う設計として、値と型の組を得た根拠に未確認の仮定があるかを追い、`.open_` で渡す場合分けと `.never` の両方に同じ条件を課す案を選ぶ。`rewrite` の結果には等式の根拠も引き継ぐ。仮定に依存する場合分けから得た欄や事実も同様に扱う。独立した引数から得た欄はその引数の根拠で判断できる。これは設計案で、実装・十分性の証明は行っていない。

第1節の誤受理だけを止める最小の保守的な差分候補は、`openUp` の入口で状態を捨てる前に拒否する1行である。**未適用・未試験**。第2節の拒否は直らず、独立した場合分けの拒否がさらに増え得る。

```diff
 def openUp (v a : Expr) : R α := do
+  if (← get).unsure then throw (.wrong "cannot justify this case split")
```

`.open_` に印を足して終了時に論理和を返すだけでは、直接の例で消えた比較を取り戻せない。`.never` の制限だけを外すと、対照試験の `empty` 64件を見逃す。個々の構文や空の行だけに例外を設ける案も、`mixed` のため採らない。

## 5. 再現と作業範囲

複製のルートで順番に実行する。最初に残っていた古い `.olean` には `Case.unsure` がなかったため、対象を再ビルドした後の結果だけを集計した。`unsure.sh` は対象のビルド後、`.lake` 内に対照用モジュールを一時生成し、`inAll` に1か所だけある `unsure := true` を `false` に変え、別の `LEAN_PATH` で同じ試験を繰り返す。対照用モジュールは終了時に削除する。

```sh
export LEAN_NUM_THREADS=1
sh research/scripts/meaning-reread/unsure.sh
export LEAN_PATH="$PWD/.lake/build/lib/lean"
lean -j1 --run Tests/SourceGaps.lean
lean -j1 --run Tests/OneReread.lean
for f in research/scripts/meaning-reread/Higher.yuta research/scripts/meaning-reread/Reverse.yuta research/Right/refused/*.yuta research/scripts/meaning-reread/UnsureRefused.yuta
do
  ../four/yuta-main "$f"
  ../four/yuta-recorded2 "$f"
done
```

`lake build Tests.SourceGaps Tests.SourceSearch Tests.OneReread` は成功。既存試験全体の対照版での再実行、全例・全入力の網羅探索、3,000本の再試験、`lake build Yuta yuta Tests` は行っていない。反例で停止したので、証明の修理、`Filled` の除去、定理の前提を満たす例の構成は未着手。今回証明した文と、それに対する `#print axioms` の出力はない。

追加したファイルは `research/` の次の4点。

- `MeaningRereadUnsureResult.md`（本報告）
- `Unsure.lean`（再現、状態検査、無作為試験）
- `UnsureRefused.yuta`（正しい変換の拒否例）
- `unsure.sh`（現行版と対照版の逐次実行）
