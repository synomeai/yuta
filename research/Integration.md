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

- [MemoryReuse](MemoryReuse/README.md) は手元の research.Memory.Acceptance に接続した。受理から acceptedTerm、予算から Budget.upper、正規形の一致から Compute.starSettled を使う。モジュールの結合は linkStored が計算した同じ改名を使う。27 モジュールの宣言は Audit で検査できる。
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
