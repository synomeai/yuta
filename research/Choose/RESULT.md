## 規則ごとの状態

- 1部品で1役割を全部埋める検査と候補分離　実装済み。旧 `implementations` の「重複なしなら合算」「重複ありなら use と for の連結成分に分割」の **2経路** を削除した。これは分割か候補かを判定する二択1か所の両枝を数えたもの。プログラム全体の条件文の純減数ではない。分けないと書けない例は0件。
- Spec の採用、Proof の引数、旧構文の拒否　実装済み。利用側は `use S;` のみ。採用を上書きする構文、別名なし。
- 組の型、未完成、未指定、非採用の組の検査、指定先不在　実装済み。個別試験が通った。
- 片方の役割だけ必要な Spec　実装済み。必要な項1つをコロンの前に書く。`Spec I : S` と `Spec P : S` の区別は本体のない宣言から決まる。
- 利用側・比較・交換　採用を Spec の意味から除外した。Queue の組を替える個別試験が通った。
- 両パーサー・印字・照合・例・文書　実装済み。印字と再解析はランダム2万件で一致。Descent・Machine の照合も通った。editor/ はない。

## 検証

対象は `26791809`。実装、核、受理についての定理の文に今回の追加変更はない。ビルドは `lake build Yuta yuta Tests one-parser round-trip host source-meaning one-link qualified`（674ジョブ）が成功した。Descent と Machine はどちらも証明まで含めて `checked`。新しい Examples/Choice.yuta は Low で L、High で H を返した。

### 指定の8項目はすべて合格

- `Tests/one.py` は修正後に最後まで合格（`.work/new/retryone.log`）。`suite.log` の失敗は修正前の記録。Frame の Direct で `law layout` を `law other` に改名すると、まず `unfinished` と `ByDirect: nothing fills Frame.layout` が出る。必要な法則も残して余分な宣言を加えると `Frame has no other` が出る。この2件を分けて確認した。生成表 YutaSets を含む入力に限り、Descent の検査が120秒に達したため上限を600秒にした。
- `Tests/choose.py` と `Tests/pieces.py` は最終ビルド後に合格（`.work/new/lastfocus.log`）。以後、処理系とこの2試験は変わっていない。
- `Tests/outside.py`、`Tests/spec_parts.py`、`Tests/one_limits.py`、`Tests/diagnostics.py`、`round-trip` の5項目を名前で指定して直列実行し、5件とも合格（`.work/new/targeted.log`）。spec_parts は検査7件、実行48件の一致、誤り5件の拒否を確認した。round-trip はランダム2万件と Examples の100ファイルで印字後の再解析が一致した。

### 試験の範囲

前回の全試験は途中で停止し、今回は全試験を起動していない。`.work/new/suite.log` で成功した `one-parser`、`codegen.py`、`source-meaning holes 4000`、`one-link long`、`search.py`、`conflict.py`、`OneLexer.lean`、`OneReread.lean`、`source-meaning 4000`、`qualified 4000` は再実行していない。one-parser は Examples の100ファイルと変更例476件で両実装の結果が Lean と一致した。`Tests/layers.py` も前回単独で合格した。

この変更で実行していないのは `Tests/long.py`、`Tests/tools.py`、`Tests/SourceGaps.lean`、`Tests/OneGenerate.lean`、`Tests/lex_search.py`、`Tests/ecosystem.py` の6項目。

### main との比較

旧版に渡すコピーだけ Proof の引数を for に戻した。既存の Examples 99件・research 42件を単独で渡した場合、OneLink の組15件、Frame と Queue の実行4件、Queue の比較と移行実行各1件、one_limits の受理例257件・拒否例186件（試験の不足診断を調整する前）で合否と実行結果がすべて一致した。合計605件。単独入力では依存ファイルが足りず最初に指摘するモジュールが違うものが6件。one_limits では不足を先に示すものが2件、証明の引数の表記が3字短くなって位置が変わるものが警告1件と拒否4件。追加の Choice.yuta は旧版が採用の構文を読まないので別集計。

## 分割の調査

変更前の Examples 99ファイル（Impl 43、Proof 30）、research 42ファイル（Impl 17、Proof 14）、Tests・docs は .yuta が0ファイル。各部品の宣言と対象の Spec の穴を照合。別実装、異なる版、作成途中の CopyDraft、生成される Exchange を分割と区別した。分けないと書けない例は見つからなかった。旧 Tests/pieces.py は45プログラムから134通りを作る。112通りで Proof が複数になり、うち34通りでは複数に宣言がある。元のまとまった形がある。Tests/one.py の Q と one_limits.py の S も、分けていた宣言をまとめて試験を更新した。

## ファイル不足時の検査範囲

指定先の Impl が未提供で、依存する Proof だけが手元にある場合、組の型の表記と法則の揃いを検査する。具体的な実装の構築子や計算を使える Proof 本文は、Impl のファイルがそろって初めて検査できる。この組は実行には渡さない。ほかのファイルがそろっている候補は検査する。実装がなくても `?order` には操作を混ぜず、法則だけを表示する。
