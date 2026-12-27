# 証拠の添字と入れ子のパターン

**条件付きで外せる。** `limits/refine/goal.yuta` の帰納法と、`limits/programs/4-*.yuta` の全例を原文のまま受理する。核、原文の意味、独立した照合は変更していない。任意の等式を解けるわけではない。特に循環や、未知の関数を逆向きに解く必要のある場合は、枝を省く根拠にしない。

## 先に調べた反例

### 帰納法で目標が変わらない

`Ok(r)` の場合分けでは、元の `motiveOf` も変数 `r` を抽象化できた。ところが再帰の前に `nameCalls` が `nul(r)` に名前を付け、その名前だけが目標に残っていた。`OE` でも `nul(r) == Y` のまま止まる。先に調べる引数に添字中の変数を含めると、`OE` で `nul(E)` が計算でき、`OL` で帰納法の仮定を使える。別の引数 `z` と証拠 `r == z` は不要になった。

この変更だけでは `bad(q, n)` や `bad(r, n)` と書いても通った。`n : Ok(p)` に対する帰納法の仮定はすでに `p` で具体化されている。従来の `selfCall` は残りの引数だけを適用し、添字の引数に何が書かれたかを見なかった。元の版でも次の変更をした回避版が通る。

```sh
sed 's/good(p, n, p/good(q, n, p/' limits/refine/way_round.yuta > .lake/wrong-index.yuta
.lake/build/bin/yuta .lake/wrong-index.yuta
```

これは記述の誤りを見逃す例で、偽の結論を証明した例ではない。純粋な等式の法則では照合が命題だけを読む場合がある。そこで `RecSite.indices` に引数位置と添字位置の対応を記録し、実際に選んだ部分の型から添字を取り、書かれた引数の正規形と比べる。上の変更は今は拒否する。子の添字も親と同じなら `f(n,r)` のように固定した書き方も通る。辞書式の接頭部を比較する規則は維持した。

### 省くと誤る場合

以下の `V` は試験で使う短いベクトルである。

```yuta
data N { Z; S(N); }
data V(n:N) { E:V(Z); C(index n:N,N,V(n)):V(S(n)); }
```

- `v:V(S(n))` に `C(i,x,C(j,y,r))` しか書かないと `n=Z` で `C(Z,x,E)` が抜ける。`Fin(S(S(n)))` でも内側の `FZ` は可能である。
- `v:V(add(a,b))` で `E` を省くと `a=b=Z` が抜ける。変数や停止中の呼び出しを、異なる構成子として扱う案は採れない。ただし `Ok(left(r))` を開けば、目標や後続引数中の同じ `left(r)` 全体は変えられる。`r` の値までは決まらない。
- `D(t,Or(t,q))` と `D(r,r)` から得る `t=Or(t,q)` を展開し続けてはいけない。`n=S(n)` も同じ。代入先に自分が残る場合は解かず、空の `match` は拒否した。有限木の非循環性を示す証明は生成しない。
- 線形の外側の値は一度開いた後も核の文脈に残る。初版では内側でこれを再び引数にし、残りを正しく返しても使用量で拒否された。置き換え済みの古い資源を運ばないようにした。到達可能な枝で残りを捨てる例は拒否する。
- `C(i,x,r) => x` で `r` が変数のままの法則と、入れ子の枝を先に置いた後に `_ => Z` を置く法則を `refl` で検査した。枝の順を無視したり、必要のない残りまで開いたりすると、これらの計算は保てない。

次の例は変更前に通り、残った構成子すべてに等式を付けた試作では通らなくなった。`f` にだけ等式の引数が入り、変数 `v` の上で二つの除去が同じ項にならない。同じ理由で `f(n,v)==f(n,v)` を場合分けして示す法則まで動機の型が合わなくなった。

```yuta
fn f(index n:N,v:V(S(S(n)))):N { match v { C(i,x,r) => x; } }
fn g(index n:N,v:V(S(n))):N { match v { C(i,x,r) => x; } }
law same(index n:N,v:V(S(S(n)))):f(n,v)==g(S(n),v) { refl }
law whole(index n:N,v:V(S(S(n)))):f(n,v)==f(n,v) { match v { C(i,x,r) => refl; } }
```

このため、等式が必要かもしれないときは、まず共通の形だけで枝を作る。失敗したらその試行の状態を戻し、同じ手続きを残った等式付きで使う。二つの法則は `same open eliminator` で検査する。複数の入れ子で試行をやり直す費用については上限を測っていない。

具体的な正負の組は [Tests/one_limits.py](../Tests/one_limits.py) の `REFINE` 以降にある。

## 変換

[Indices.lean](../Yuta/Surface/Indices.lean) の `indexStep` は、等しいはずの二項を一段読む。左の変数が右に出現しなければ代入候補、構成子の族・番号・欄数が違えば矛盾、同じなら欄の等式の列、それ以外は保留となる。欄への分解は次の比較を作る途中の操作である。代入の前には両辺の束縛の深さをそろえる。

1. **動機で計算できる部分。** `Indices.plan` は目標の添字と各構成子の結果を横に並べる。残っている全行が構成子の比較を進められる列で、違う構成子の行を落とし、同じ構成子の欄をその位置に展開する。再帰では訪れる子の添字も行に入れる。`motiveOf` はこの列の検査を大きな除去として再生する。落ちた行は自分の型が目標になるので、元の値を組み直して返す。
2. **変数と後続引数。** 変数の位置は動機の引数で抽象化し、枝で構成子の結果を入れる。`Indices.refine` が法則や添字で使える名前にも反映する。`dependents` は型の依存を古い順にたどり、変わる引数を一緒に動機へ移す。通常の分岐、帰納法、等式に沿う移動で共用する。
3. **計算が止まる部分。** 通常の分岐で必要になったとき、残った構成子や同じ添字の再出現について動機に等式を足し、元の位置で反射律を渡す。`constraints` は新しい欄を古い値で解き、残る等式の型と証拠にも代入する。後続の欄を束縛した関数ごと `transport` で運ぶので、欄同士が依存していてもよい。未解決の等式を根拠に枝を消すことはない。
4. **等式の証拠。** 同じ構成子なら `injectFields` で射影し、違うなら `absurd` で閉じる。両者とも `underEquation` で等式の両辺を調べる。原文の `inject` と `absurd` も同じ判定と項生成を使う。矛盾で閉じる枝の線形の欄は目標の引数にし、生成した関数へ一度ずつ渡す。外部の資源を動機へ動かすかどうかは、実際に組み立てた枝の到達可能性から決める。

`V(S(S(n)))` なら外側の `S` は動機で分かれる。次の `i=S(n)` は枝の等式に残る。これで `V(i)` の欄を `V(S(n))` で開くことができ、内側の `E` を除き、`V(n)` を返せる。

`Le(n,S(m))` では `LZ(b)` の第2添字が変数なので列全体の計算は止まる。`LS` では `S(b)=S(m)` を射影し `b=m` で `Le(a,b)` を運ぶ。`pred` を組み込む専用の動機も考えられるが、他の構成子の欄や重複した添字でも同じ等式処理が使えるため採用しなかった。

深い形だけを動機で調べる案では、まだ変数の `i` を調べる所で型の計算が止まる。特に、内側を開かず `C(i,x,r) => r` で `V(S(n))` を返す例でも情報が要る。逆に全列に常に等式を要求すると、再帰の子にまで元の添字との等式を要求してしまう。計算で進める列を先に処理し、通常の分岐の残りだけに証拠を使う形を選んだ。`Reread.agree` の構成子分解と事実の蓄積を参考にしたが、独立した読み手からこの変換を呼ぶ箇所はない。

## 証明の範囲

- `indexStep_bind` は返した代入を両辺に一度施すと同一の項になることを示す。
- `indexStep_clash` は構成子を保つ任意の解釈で両辺が等しくならないこと、`indexStep_fields` はそのような解釈での等しさと全欄の等しさとの同値を示す。解釈には `f(intro k j xs) = intro k j (xs.map f)` を仮定する。恒等写像や変数への同時代入はこの形である。
- 証明は一段の判定についてである。文脈の選択、等式を順に運ぶ処理、動機と枝を含む変換全体を証明したわけではない。生成した項は毎回、核で検査する。
- [Tests/Certified.lean](../Tests/Certified.lean) の `nested` は `certify` が成功し、`second` と `rest` の `total?` がともに引数2個を返す。`zero` と `pair` を与える `applied?` と `answer` の値も検査した。一般定理の文と前提は変更していない。
- さらに `Tests.Certified.holds` に `goal.yuta`、`way_round.yuta`、`4-nested.yuta`、`4-inner-value.yuta`、`4-le.yuta` の原文をそれぞれ渡すと全件 `some true` だった。これは `certify` の成功であり、純粋な等式の法則について書かれた証明の各手順を独立に照合したという意味ではない。

```text
'Surface.indexStep_bind' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.indexStep_clash' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.indexStep_fields' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Program.right' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Program.halts' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Program.total' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## 変更量

基点は `exp/remaining-4` の `4b2db05`。コミットは作っていない。行数は空行とコメントを含む。`| … =>` は行頭の空白を除いた後に `|` で始まり `=>` を含む行の数で、分岐の大きさの目安とした。

| ファイル | 変更前 | 変更後 | 分岐行の変化 |
|---|---:|---:|---:|
| Yuta/Surface/Terms.lean | 1,708 | 1,639 | 230 → 212 |
| Yuta/Surface/Indices.lean | 0 | 131 | 0 → 12 |
| Yuta/Surface/World.lean | 536 | 538 | 90 → 90 |
| Tests/Certified.lean | 211 | 225 | 6 → 6 |
| Tests/SourceMain.lean | 22 | 24 | 2 → 2 |
| Tests/SourceSearch.lean | 355 | 398 | 34 → 34 |
| Tests/one_limits.py | 725 | 814 | 対象外 |

ほかに本書 `docs/nested-patterns.md` を追加した。`Indices.lean` のうち実装は71行、証明と公理の表示などが60行。変換の3ファイルを合計すると実装は2,244行から2,248行へ4行増え、上記の分岐行は320から310へ減った。証明を含むと2,308行、314分岐行。コメントと文字列を取り除いた実装の `if`、`unless`、`match` の出現回数は計327から335へ増えた。`IndexShape` の3種類と個別の走査、空の分岐専用の除去、到達可能性の再判定を廃止した一方、添字の引数照合や代入の向きの判定が加わった。

## 残る制限

- 動機で直接場合分けする添字と等式を追加する添字は、原則として添字を持たない族の値。`N` に限定していないが、依存する欄の射影に異種等式が要る場合などは一般化していない。
- 通常の分岐で等式から解くのは、古い値だけで書ける新しい欄。実行する関数では `index` の欄に限る。循環する式や関数の逆算、保留した全等式を内側で何度も解き直す探索は行わない。再帰の動機では全ての訪問先に共通する計算だけを使う。自己呼び出しで追加した照合は、直接の変数として現れる添字引数が対象。
- 結果の型が外側と内側で決まる二つの添字を使う例は通る。一方、等式の残る位置で、場合分けした**値そのもの**を元の型のまま関数へ渡す目標は断られる場合がある。例えば次は `whole` の動機の中で `f` の要求する長さが合わない。法則自体は `match` を省いて `refl` と書けばよい。

```yuta
Library M {
  data N { Z; S(N); }
  data V(n:N) { E:V(Z); C(index n:N,N,V(n)):V(S(n)); }
  fn f(index n:N,v:V(S(S(n)))):V(S(n)) { match v { C(i,x,r) => r; } }
  law whole(index n:N,v:V(S(S(n)))):f(n,v)==f(n,v) {
    match v { C(i,x,C(j,y,r)) => refl; }
  }
}
```

## 再現

リポジトリの根で実行する。Python の2試験は同時に起動するプロセス数を1にした。

```sh
export LEAN_NUM_THREADS=1
lake build Yuta yuta Tests.Certified source-meaning
python3 limits/today.py .lake/build/bin/yuta
.lake/build/bin/yuta limits/refine/goal.yuta
.lake/build/bin/yuta limits/refine/way_round.yuta
for test in Tests/one_limits.py Tests/spec_parts.py; do
  python3 -c 'import sys, concurrent.futures as c, runpy; pool = c.ThreadPoolExecutor; c.ThreadPoolExecutor = lambda n: pool(1); runpy.run_path(sys.argv[1])' "$test"
done
.lake/build/bin/source-meaning nested 1000
.lake/build/bin/source-meaning nested 1000 broken
.lake/build/bin/source-meaning lex 1000
.lake/build/bin/source-meaning 4000
.lake/build/bin/source-meaning holes 1000
lake env lean --run Tests/OneReread.lean
```

## 確認結果

指定のビルドと試験をすべて実行した。

| 試験 | 結果 |
|---|---|
| ビルド | 525 ジョブ完了。`Tests.Certified` の既存17組と追加の `#guard` が成功 |
| `today.py` | 4番は手書き版を含む4件とも `checked`。変更前との差は `4-nested`、`4-inner-value`、`4-le` の3件だけ。`2-negative` も引き続き拒否 |
| `limits/refine` | `goal.yuta`、`way_round.yuta` ともに `checked` |
| `one_limits.py` | 受理166件、拒否157件が期待どおり。追加分は受理19件、拒否9件 |
| `nested 1000` | 1,000件生成、全件受理。全件が新しい入れ子を使い、うち3段514件、線形484件。9,944呼び出しで不一致・省略とも0件 |
| `nested 1000 broken` | 同じ1,000件の誤変換が核を通り、9,944呼び出し中4,972件が不一致。意味の比較と再照合がそれぞれ全1,000件で誤りを検出 |
| `source-meaning 4000` | 固定例は1,680呼び出し、法則609件で誤り0件、既存の比較対象外18件。生成4,000件を全件受理し、305,456呼び出しと1,236等式で差0件。続いて実行される辞書式4,000件も全件受理、80,240呼び出しで差0件 |
| `holes 1000` | 1,000件生成、全件受理。164,028呼び出しで差0件 |
| `lex 1000` | 1,000件生成、全件受理。19,984呼び出しで差・省略とも0件。上の4,000件と同じ初期値から始まるので合算しない |
| `OneReread` | 21組で1,727件を検出、影響のない変更42件、見逃し0件 |
| `spec_parts.py` | 7件の検査、36件の実行が一致 |

`nested` は初期値1で、添字と構成子の名前、線形性、深さ、変数名の順序、返す欄と真偽の反転を選ぶ。生成数は重複を含み、原文の文字列で数えると236種類だった。全例が選んだ値と内側の残りを組で返す。`broken` は原文を2つの読み手に固定し、変換に渡す側だけで返す欄を一つずらす。各例で少なくとも1回は比較し、省略や型検査の失敗を検出に数えない。通常版での一致も、誤変換での計算結果の違いと再照合の拒否も例ごとに要求する。

指定外の `Tests/run.py` 全体、`context-search`、`parameter-search`、`one-link`、`lex_search.py` は実行していない。有限の比較で、全入力での意味の一致や停止を新たに証明したわけではない。
