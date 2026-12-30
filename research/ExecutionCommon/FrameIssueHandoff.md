# 評価環境と子式の所有権

現行の `TermOK`、`Frame`、`allAt` に接続した版。旧作業ツリーでの
`Issued`・`Direct.Output` と並列実行器の一体化はここでは仮定しない。

```sh
sh research/ExecutionCommon/check-order.sh
sh research/AutoRegion/check-joint.sh
```

- [FrameIssue](FrameIssue.lean) の `evaluated` は同じフレームで子式への分配と生成された命令の実行を保証する。閉じた代入結果の型付けと命令生成成功が前提になる。分配を展開するのは対、直接のラムダ適用を除く関数適用、構築子で、ほかの規則に対する `Distributed` は `True` である。
- [SeqIssue](SeqIssue.lean) の `two_order` と `field_order` は比較用。フィールドの型付け順に沿う権利列が存在し、同じ番地に二重の要求がない場合に総量を保存する。実行フレームに権利列を持たせる必要はない。旧コンパイラが出力する列との一致は未証明。
- [反例](SeqIssueTests.lean) では総量から左右を復元できないこと、子に親の使い切りを要求できないこと、予算検査前の権利分割の危険を示す。定数関数も環境全体を捕捉するので、未使用スロットを落としただけでも値の構造的等値は一般には保てない。
- [JointRuns](../AutoRegion/JointRuns.lean) ではカーネルと Machine と同じ `Val.feed` を番地に対して使う。`joint` が値と物理表現の対応を担う。基本の `run` は配列の末尾を縮める。任意番地の解放・再利用は [JointRelease](../AutoRegion/JointRelease.lean) と [JointShared](../AutoRegion/JointShared.lean) で別に条件を証明する。

`owner` がすべての番地で `none` を返しても、所有者に関する片方向の条件は成立する。
完全な回収には、捕捉環境を含む到達可能性と所有者の対応が必要になる。
