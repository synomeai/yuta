# 照合の証明

- `Yuta/Surface/Agreement.lean` と `Yuta/Surface/Compared.lean` を修正した。実行側の変更はない。
- `lake build Yuta yuta Tests` 成功（609 jobs）。`equalSame` の文を維持した。
- `look` は現行の二通りの判定を記述する証明用の定義。両方の判定で定数を開いた後の項を使う。
