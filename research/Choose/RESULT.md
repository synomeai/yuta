1. コマンドとホストへの接続　実装済み。yuta と host のビルド、Frame の未指定の検査、Queue の指定あり・なしの実行を確認。
2. yuta の文法と OneParser　実装済み。両方式の文法の証明が通った。全例との照合はこれから。
3. 試験と言語文書　Tests/one.py の Frame の期待値を更新。
4. 比較　main は未実施。exp/many は参照なし

## 作業開始時点

この CHO は exp/choose-2 の d7048503（import exp/choose-2 fc721c0d2）で、親は 3636a847。指定の実装途中の5ファイルを確認した。git show で exp/many と origin/exp/many のどちらからも Tests/many.py を取得できなかったため、試験は新しく書く。main の比較には指定された ../MN/.lake/build/bin/yuta がある。

## 最初の確認

- `lake build Yuta yuta Tests one-parser round-trip` 成功（659 jobs）。試験用の host、source-meaning、qualified、one-link もビルド。
- sets.py で再生成（39 names、42 kinds、38 sets）。Descent と Machine それぞれの文法と証明を yuta で検査し、両方 checked。指定を含むファイルの round-trip 成功。
- Tests/layers.py が実在する文書リンクを検査するため、配布されていない choose.bundle のリンクはファイル名表記に直した。規則は変更していない。
- 追加確認中の点は、別プログラムで検査する実装からの依存先と、未選択の Spec と別の Spec の実装が同居する場合の扱い。
