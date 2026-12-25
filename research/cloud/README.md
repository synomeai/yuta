# クラウド資料

ChatGPT ライブラリに残っていた2026年12月の yuta 関連資料100件の行き先と、独立した記録として残すものを置く。

| 場所 | 内容 |
|---|---|
| `a7-scale/` | A7.1〜7.5 の有限模型と Python 実験、大規模開発の検討 |
| `foundations/` | F4〜F7 の初期実験、独立した Lean 模型3件(`lake build CloudModels`)、紹介ページ、引き継ぎメモ |

`a7-scale/` と `foundations/` の文書は過去の記録で、本文中のパスやリンクは当時のもの。

## 本体に統合したもの

- Git bundle の全コミットと基礎研究の50ファイルは、本体の Git 履歴にある。B4.3 と基礎研究のパッチも適用済み。
- CS17〜Z5 の最終版パッチは2026-12-25に統合した。Lean 43件は `research/CSZ/`、Python 15件は `research/scripts/`、文書は [notes/csz](../notes/csz/README.md) にある。
- Z1 の代表定理の一覧は `python3 research/scripts/z1_audit.py --report` で作り直せる。Z2〜Z5 のケースデータは `z2_finite.py` などの出力と一致する。

統合前の資料とパッチは Git 履歴のコミット `4ed46fa` にある。

[manifest.csv](manifest.csv) は元の100件の目録で、パスは整理前のもの。各ファイルの SHA-256 と取得元を確認できる。
