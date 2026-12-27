# 外したコマンドと、失われた機能

2026-12-25 に、以前の世代のコマンドを外し、続けて旧核とそれを使うコマンド、最後に以前の構文とそのコマンド(`yuta-old`、`yuta-gen`)も外した。今の `yuta` にない機能を、作り直すときの出発点として記録する。

外す直前の状態はタグ `archive/old-commands` にある。ファイルは `git show archive/old-commands:YutaGen/Recover.lean` のように読める。動かすときは別のフォルダに取り出してビルドする。表でリンクのない `docs/x.md` は、タグ `archive/old-docs` で読める。

```sh
git worktree add ../yuta-old archive/old-commands
cd ../yuta-old && lake build yuta7 k102 k103 k104 k105 deliver k11
```

## 失われた機能

| 機能 | コマンド | できたこと | 限界 | 説明 |
|---|---|---|---|---|
| 仕様からの実装の列挙 | `yuta7 SPEC OUTPUT`、`--guided` | Spec だけから実装と証明の候補を全部作り、検査に通った組を番号付きで出す。二セルの更新では、拒否の条件がある仕様で1件、ない仕様で6件 | 変数、対、Store の二択に限る。帰納法や補題は見つけない | A7(`docs/a7.md`)、A7.16(`docs/a713.md`) |
| 仕様の抜けの発見 | `yuta7 --probe-store` | 同じ仕様を満たす候補を動かし、結果が食い違う入力を見せる | Store の呼び出し方だけ | A7(`docs/a7.md`) |
| 実装からの法則の推測 | `yuta7 --infer-store` | 既にある実装から、応答ごとの法則と証明を取り出す。複数の実装なら共通する法則だけを残す | 応答全体の一致だけ。不具合も法則になるので、利用側の要求の代わりにはできない | A7.6〜A7.12(`docs/a76.md`) |
| 実装どうしの比較 | `yuta7 --compare-store` | 各欄がどの入力から来るかと、応答の間で共通する関係を示す | 診断用。証明は出さない | A7.15(`docs/a713.md`) |
| 再送の処理 | `k102`、`f12` | 送信を拒否されたときだけ権限を受け取り直し、一度だけ再送する。応答が失われた場合は再送しない | 専用の構文と実験用のホスト | K10.2(`docs/k102.md`) |
| 保存先の交換 | `k103`、`k104` | 再送の途中で保存先を替えても、記録の並びが保たれることを確かめる。移行の処理と証明の組を候補から補う | 登録済みの証明だけを使う | K10.3(`docs/k103.md`)、K10.4(`docs/k104.md`) |
| 貸し出したバッファの返却 | `k105` | 読み取りの権限を貸し、全部返ってから解放する。読み出しの実装を替えられる | 長さ3の例 | K10.5(`docs/k105.md`) |
| 配布物の作成と照合 | `deliver` | 部品と依存先のソースを記録にまとめ、受け取り側が全部を検査し直して、記録と一致したものだけを受理する | 提供元の認証はしない。K11 の構文に限る | [K11 の配布](../design/delivery.md) |
| 法則を指定した結合 | `k11 link` | 入口と、守らせる法則を受け取り側で指定して部品をつなぐ | K11 の構文に限る | K11 の結合(`docs/linker.md`) |

次の証明と試験は残っているので、作り直すときに使える。

- 生成と推測の対応(ガロア接続)の定理は Relation.lean(タグ `archive/before-release` の `research/Polarity.lean`)。共通する法則が最大になる定理 `greatest` はタグの `YutaGen/Recover.lean` にだけある。
- 再送、保存先の交換、バッファ、配布の本体と Lean の試験は `K10/`、`K11/`、`Tests/` に残した。外したのは実行の入口と、それを呼ぶ試験である。

## 代わりのあるもの

| 外したもの | 代わり |
|---|---|
| `yuta4` | [一つの言葉](../language.md)の `yuta` に Spec と使う側を渡す。以前の代わりだった `.yutap` も外した |
| `testExchange` | `yuta` に同じ Spec と別の Impl を渡す。動いている状態も移すなら [`yuta --exchange`](../one-search.md#交換) |
| `k101`、`k102f`、`k106`、`k106compare`、`verifyBuffer` | 後の世代で置き換わった試作。結果は K10.6(`docs/k106-results.md`) などの記録に残る |
| 計測用の `r4bench`、`lookupbench`、`k7bench`、`k91bench`、`k95bench`、`k98cost`、`k98profile`、`k104cost`、`f6bench` | なし。測った値は各記録に残る |

## 旧核と一緒に失われた機能

2026-12-25 に、古い検査の核(`YutaCore`、`YutaCheck`、`YutaLink`)と、それを使っていたコマンドを外した。直前の状態はタグ `archive/old-kernel` にある。

```sh
git worktree add ../yuta-old-kernel archive/old-kernel
cd ../yuta-old-kernel && lake build yuta-old yuta6 yuta8
```

| 機能 | コマンド | できたこと | 限界 | タグの中の場所と説明 |
|---|---|---|---|---|
| 状態の保存 | `yuta6` | 検査した部品を別のプロセスに渡し、受け取り側が検査し直してから、ファイルの二セルを更新する | 契約は二セルの更新に固定 | `YutaRun/Package.lean`、`Store.lean`。A6(`docs/a6.md`) |
| 中断からの復旧 | `yuta8 recover` | 書き込みの応答が失われたとき、確定したか、していないか、判定できないかを後から調べる | 保存先は1つのファイル。電源断への耐性は確かめていない | `YutaRun/Persistent.lean`。A8(`docs/a8.md`) |
| 旧形式からの移行 | `yuta8 migrate` | 旧形式のデータを、読み出す値を変えずに新形式へ移す | `store-v1` から `v2` だけ | `YutaRun/Packed.lean`。A8(`docs/a8.md`) |
| `.yutap` の接続 | `yuta check`、`run PROJECT.yutap` | 仕様、実装、証明のファイルと、使う提供者を1つのファイルで指定する。提供者を決めずに利用側だけを検査することもできる | 項を直接書く構文 | `YutaRun/Project.lean`、`YutaLink/`、`YutaLang/Resolve.lean`、`Open.lean`。B0(`docs/b0.md`)、B1(`docs/b1.md`) |
| 項を直接書く構文 | 上の全部 | 型や関数を引数に取る関数を、型理論の項で書く | 帰納型を直接は書けない | `YutaLang/Lower.lean` |

部品の接続と、型を引数に取る関数は、[一つの言葉](../language.md)の `yuta` で書ける。保存、復旧、移行に代わるものはない。生成は [`yuta --fill`](../one-search.md) にある。

**保存と復旧を作り直すときの要点。** 次の動作は `Tests/persistent8.py` と `Tests/delivery6.py`(どちらもタグの中)が確かめていた。

- 受け取った部品を、書き込みの前に受け取り側の仕様で検査し直す。部品の側が仕様を選べないようにする。
- 拒否されたら状態を変えない。成功したら世代を一つ進め、古い世代の要求を断る。
- 新しい内容を別のファイルに書き、読み直して一致を確かめてから置き換える。途中のファイルが残っていれば、次の操作の前に復旧を求める。
- 書き込みの途中で止まっても、確定したかどうかを後から判定できる。判定できないときは再送しない。
- 旧形式のデータを移すときは、変換の前後で読み出す値が同じことを確かめてから置き換える。

新しい言葉では、世代と権限を線形な型で、保存先への要求と応答を約束の側の型で表し、ファイルを扱う部分だけを実行環境に置くのが出発点になる。

外した定理と、代わりに UK にある定理は [移行の記録](../kernel/uk-migration.md#外したファイル) にまとめた。

## 以前の構文と一緒に失われた機能

2026-12-25 に、一つの言葉になる前の構文と、それを使うコマンド `yuta-old`、`yuta-gen` を外した(UK-H22)。直前の状態はタグ `archive/yuta-old` にある。

```sh
git worktree add ../yuta-before-one archive/yuta-old
cd ../yuta-before-one && lake build yuta-old yuta-gen
```

このコマンドだけにあった仕様からの生成、書きかけの候補の探索、2つの仕様の比較、部品の交換は、[穴を埋める1つの操作](../one-search.md)として `yuta` に作り直した。次のものは作り直していない。

| 機能 | コマンド | できたこと | 今 |
|---|---|---|---|
| 部品の列の探索 | `yuta-gen`、`yuta-old compose` | 要素を並べ替える部品をつなぐ順序と、後段から逆算した中間の仕様を見つける | **失われた。** `--fill` は部品をつなぐ長い式を見つけられない。B3.1(`docs/b31.md`)、B3.2c(`docs/b32c.md`) |
| 選択の保存と取り消し | `yuta-old draft` | 決めた式と証拠に番号を付け、保存、撤回、再開する | 作らない。決めたことを文に書けば、保存は文そのもの、撤回は文を戻すことになる。B4.4(`docs/b44.md`) |
| 機械が読む診断 | `goals`、`compare`、`verify` の JSON | 穴の期待型、残る資源、入出力の全件の差を JSON で返す | **失われた。** 同じ内容の一部を文字で表示する。B4.1(`docs/b41.md`)、[B4.5](../design/b45.md) |
| 専用の状態とスレッドの構文 | `Batch`、`thread` | 操作の列を順に実行し、状態を引き継ぐ | 要らない。操作の列は普通のデータ型と再帰で書ける([Bounded](../../Examples/Bounded/Spec.yuta)、[History](../../Examples/History.yuta)) |
| 公開モデルと証明の専用の言語 | `model`、`induct`、`Std/` | 法則を帰納法で証明する手順の言語と、自然数、列、履歴の補題集 | 要らない。証明は普通の関数として書く。補題集は [Laws](../../Examples/Laws.yuta) などに、使うものだけ書き直した。P1(`docs/p1.md`) |
| Lean への書き出し | B6.4 の `export` | 以前の構文の関数を Lean の定義にして、Lean で証明する | 作らない。証明は `yuta` で書ける。B6.4b(`docs/b64b.md`) |

消えた定理は [移行の記録](../kernel/uk-migration.md#以前の構文の撤去) にまとめた。
