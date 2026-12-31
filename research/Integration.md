# 手元の物理実行を基準にした成果の照合

基準は手元の保存版 e3d73243 と GitHub main の b2bb5923。手元の作業中に加わった JointWork は基準版に含まれない。過去の math-inventory.md は別の統合案の記録であり、そこに記載された改名はこの版では行っていない。

## 全 Lean ファイルの照合

| Git 上での分類 | main | 手元 |
|---|---:|---:|
| 同一パス、同一内容 | 297 | 297 |
| 別パスで同一内容あり | 48 | 47 |
| 同一パスで内容に差あり | 175 | 175 |
| パスも内容も一致なし | 603 | 439 |
| 合計 | 1123 | 958 |

両コミットのあるリポジトリで `python3 research/math_inventory.py b2bb5923 e3d73243 /tmp/ycompare` を実行すると、files.tsv と declarations.tsv を再生成できる。ファイル全体が一致しなかった main の 778 ファイルについて、各宣言の先頭から次の宣言の直前までを照合した。区分はパスの接頭辞で、内訳を別掲した分を親から除く。

| main の領域 | 同文の断片あり | 残る theorem・lemma | その他の残る項目 |
|---|---:|---:|---:|
| Tests | 597 | 81 | 763 |
| Yuta/Kernel | 273 | 45 | 31 |
| Yuta/Kernel/Memory | 0 | 307 | 243 |
| Yuta/Kernel/OneContext | 384 | 54 | 86 |
| Yuta/Kernel/Parameters | 292 | 42 | 58 |
| Yuta/Surface | 1343 | 315 | 1553 |
| Yuta/Surface/WasmMemory | 0 | 451 | 269 |
| other | 0 | 7 | 12 |
| research/AutoRegion | 506 | 107 | 77 |
| research | 3823 | 298 | 542 |
| research/ExecutionCommon | 104 | 12 | 12 |
| research/Resources | 452 | 5 | 1 |
| research/World | 294 | 1 | 0 |

同文の 8,068 件は再利用候補。名前空間、節変数、インポート、型クラス解決が異なる場合がある。逆に、コメント、直後の end や空行の変更、別名による偽陰性もある。索引には example や #guard も含む。証明の同値や欠落をこの数だけで判定しない。

## 取り込んだ結果

- Yuta.Term.Reuse.visit_eq と Reuse.Names.visit_eq により、変化のない部分木を保った変数の写像と名前変更を、それぞれ mapVars と SigMap.act に帰着させた。大きな項の走査は手元の共有表を使う。ここでの再利用はコンパイラ内の構文木に関するもの。
- Yuta.Typing.idle の定義は同文なので Idle に一つだけ置いた。idle_eq は束縛変数の不使用を検査する実装、Prefix.build_eq は依存する引数列の持ち上げをまとめる実装を正当化する。given_eq を motive と arm で共有する。
- Yuta.Term.Shared.same_eq は部分比較に成功した場合を Names.similarTells と Yuta.Decision.Total.exactJoin から導く。失敗時は手元の正規化に戻る。
- [物理実行](AutoRegion/CertifiedExecution.md)の主定理は Closure.certifiedRun。関数表を生成せず、表の安全性証明にも依存しない。Closure.exact_heap が返り番地と全セルを参照評価に結び付ける。
- main の Kernel/Memory、Surface/Memory と 3 テストを research/Memory に置いた。検査成功から TermOK への変換は Surface.Kernel.acceptedTerm を使う。参照カウントおよびタグ付き機械は比較用で、通常の閉包実行にも CLI にも組み込まない。
- [referenceAgreement](AutoRegion/ReferenceAgreement.lean) は空文脈の TermOK に対して、手元の実行結果に対応する値と参照モデルの結果を同一の正規形で結ぶ。Holds.normal の一意性と guarantees を使う。参照モデルが停止したときの全セルの到達可能性は、そのヒープについてのみ主張する。手元の Safe から同じ結論を得るには、残余権限が保持するセルと結果からの到達可能性の関係を別途示す必要がある。

## 未統合の境界

- OneContext の main 側の Built と手元の Prepared は保持する証拠が違う。Linked.revise_exact などの結論を照合する際は、手元の実行関数を再利用できる前提を落とさない。
- main の Yuta.Term.normal の allowGlobals と手元の settled の関係、各計算規則の変更、Surface の再検査、Window、Pool、WasmMemory、研究用の各派生定理には個別照合が残る。特に Wasm の線形メモリと閉包のヒープの間に対応定理は置いていない。
- 手元の CLI の全面移行、関数表実装の完全削除、全成果の意味的な重複排除は未完了。参照先のない旧実装と、比較や停止性の証明で使う実装を区別する。

## b2bb5923 からの追加移植

- [MemoryReuse](MemoryReuse/README.md) は手元の research.Memory.Acceptance に接続した。受理から acceptedTerm、予算から Budget.upper、正規形の一致から Compute.starSettled を使う。モジュールの結合は linkStored が計算した同じ改名を使う。対象の宣言は Audit で検査できる。
- [Wasm メモリ](../docs/design/wasm-memory.md) と Pool、Deep、IRCheck は単独でビルドできる。閉包実行から Wasm への変換を証明したという主張は含まない。
- [有限除去](../Yuta/Window.lean) と Window の候補生成・検査を取り込んだ。入力は単独の Spec に限定する。候補の構築には Guess と共通の置換を使う。
- FactIndex、Group、BodyComparison の定理は現行の Yuta.Term に対して再検証した。

GitHub 版の CLI 全体との同等性は未確認。特に Wasm 生成と Window の CLI 接続、宣言の再検査には未移植の差分がある。
旧版に依存する実験を再現するには履歴を含むリポジトリで以下を実行する。現在の作業ツリーは変更しない。

```sh
old=$(mktemp -d)
git archive b2bb59235b6ece22cc063a92d8736aae5a9486fe | tar -xf - -C "$old"
(cd "$old" && lake build Yuta Tests Research yuta)
```

## 旧 main の変更を現行の規則に移す際の判断

比較範囲は `443b2eeb..b2bb5923`。名前の差は調査の手掛かりに限り、削除や同値性の根拠には使わない。

| 元の課題 | 現行の定義・検証先 | 適用範囲 |
|---|---|---|
| 法則の枝の再展開（a1bf05e3） | [checkBody](../Yuta/Surface/Terms.lean)、[lawBranches](../Tests/OneReread.lean) | 手元では関数が等式証明を使える。親と同じく、使用量を数えて通る枝はそのまま残し、法則に限って index を試す。 |
| 比較の健全性（36aff9d8） | [similarTellsOf](../Yuta/Kernel/Similar.lean)、[similarAgrees](../Yuta/Surface/Agreement.lean) | 弱簡約・名前の展開・部分比較に整合する同値関係について、成功した比較を正当化する。失敗から非同値は導かない。 |
| 大域名を許す正規形（0566a742） | [normal_iff_settled](../Yuta/Kernel/NormalForm.lean) | 大域名を許さない判定は settled と任意の定義展開に対する不変性の連言。局所変数まで閉じる必要はない。 |
| 宣言別の再検査 | [update_map](../Yuta/Surface/Recheck.lean)、[map_blocks](../Yuta/Surface/Partition.lean)、[update_blocks_eq](../Yuta/Surface/Derivation.lean) | 履歴に依存しない観測を、順序と重複を保つ任意の分割に持ち上げる。キャッシュの命中自体は履歴に依存する。 |
| 共有値の合流（6b24b3e4） | [JoinIR](../Tests/WasmMemorySites.lean)、[ソースの観測](../Tests/observations.py) | 回収計画が拒否される例と、分岐後に元の入力を返す例を別々に検査する。 |
| ワード幅での除算（af663d55） | [Op.div_pow_two](../Yuta/Surface/Wasm.lean)、[shift64_ne_div](../Tests/WasmMemory.lean) | 64 ビットに収まる任意の入力と任意の指数について、シフト距離が 64 以上なら商は 0。非零入力の 64 ビットシフトはその反例。 |
| 相互再帰型・消去された引数（6a6c42b6、34040bf2） | [ソースの観測](../Tests/observations.py) | 現行の run の結果を照合する。旧コンパイラのレイアウトや生成サイズには主張を広げない。 |

依存する文脈の最小性は [Minimality.context](../Yuta/Kernel/ContextStrengthening.lean) と [CheckedTerm.required_iff](../Yuta/Kernel/Dependencies.lean) で扱う。旧版の循環拒否は [相互インポートの再検査](../Tests/Recheck.lean) と両立しない。旧版の `givesConv` は [Gives.conv](../Tests/SourceProof/Values.lean) の適用そのものなので別名を増やさない。
