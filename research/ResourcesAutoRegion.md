# 線形性から箱と領域の解放条件を導く

変数を一度だけ使っても、その値を返せば呼び出し側から箱を読める。そこで、解放する権利と、解放後にも残す読み取りを分けて扱った。[所有権の発行](ResourcesOwnership.md) に関連する独立した実験。

## 証明した範囲

- `Authority.Ledger.releaseIff` は、整合した権利と健全なヒープ、存在する根と確保済みの対象を仮定する。解放後に権利の整合性と根からの全経路の読み取りが保たれる必要十分条件は、対象の全番地を所有し、どの根からもそこにある箱へ到達できないこと。対象は一セルでも領域全体でもよい。
- `fullReleaseIff` は到達不能な箱の辺も含めて健全性を保つ場合を扱う。所有権に加え、残す根が対象外で、残す箱から対象への直接の辺がないことが必要十分。深さで領域をまとめて返す場合、後者は既存の辺の向きから従う。
- `afterOnce` は、変数の実行需要を使い切ったことから、箱の分解、隔離、配置の一意性などを仮定して対象番地の非到達性を導く。線形性だけで解放権利は得られない。

配置は抽象的な写像。Machine の値と実メモリの対応や生成 C 全体の安全性は未証明。現行の処理系やその保証に変更はない。

## 再現手順

[実験のパッチ](ResourcesAutoRegion.patch) は [443b2eeb](https://github.com/synomeai/yuta/tree/443b2eeb00db3abc99016b98560ac46e08a2f65f) のソース配置と証明に依存する。履歴を含むリポジトリのルートから次を実行すると、一時ディレクトリだけに展開できる。

```sh
set -eu
base=443b2eeb00db3abc99016b98560ac46e08a2f65f
tmp=$(mktemp -d)
git archive "$base" | tar -xf - -C "$tmp"
git -C "$tmp" apply "$PWD/research/ResourcesAutoRegion.patch"
echo "$tmp"
cd "$tmp"
sh research/AutoRegion/check.sh
sh research/LinearMemory/check.sh
sh research/LinearMemory/Indexed/check.sh
```

展開後は `research/AutoRegion/Authority.md` と同名の Lean ファイルから読む。六つの束縛モードと需要の対応は `research/LinearMemory/README.md`、領域推論と C の比較実験は `research/AutoRegion/README.md` にある。構築と分解の相殺に関する実験も同梱した。
