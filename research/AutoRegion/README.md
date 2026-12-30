# 型付けから得る領域情報と構築・分解の簡約

`sh research/AutoRegion/check-fusion.sh` で Lean 証明を検査する。
`sh research/AutoRegion/check-fusion.sh --unified` はさらに `yuta run` と
実験用 C 出力の結果を照合し、入力を除いた確保数を比較する。後者には Python 3 と C11 コンパイラが必要。

## 証明の入口

- `AutoRegion.exactParams` は、定義本体の
  `Admit` から各引数のモードと使用量制約を取り出す。`Inference.lean` の
  結果への到達性の近似は別の研究用処理である。
- `MachineConsumption.lean` は、線形な直接の対象を最後に使用した後、
  残る項の評価でそのスロットを空にできる条件を示す。`Authority.afterIssue` が
  物理的な読み取り終了に使う前提には、他の根からの分離と番地の一意性が含まれる。
- `SourceRule.lean` は既存の簡約と再帰を用いる。`Fusion.lean`、`Cross.lean`、
  `Chain.lean` が局所式と関数境界を扱い、`Deforest.lean` と `Unified.lean` で
  リストと複数の再帰フィールドを持つ木の中間構築を省く。
- `Cut.typedCandidate` は、型付きの消去規則と実行値の対応から再帰の形の条件を導く。
  `Cut.prepare_safe` は環境と入力の条件の下で、元の実行が成功すれば変換後も
  十分な深さで同じ値が得られることを示す。

このディレクトリの処理は研究用で、CLI の通常のビルド経路には入らない。
`Extract.lean` は現行の `Machine.gen` で実行命令を取り出す。
C 出力と個々の確保数は実験で検査する。Lean の定理の対象は主に元の項、
純粋な機械、領域モデル間の関係であり、C 出力全体の正当性までは含まない。
