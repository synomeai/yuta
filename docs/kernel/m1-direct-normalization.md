# M1-N7a〜f　正規化の統合

[同名の M1-N7](m1-preservation.md) は部品の契約と保存性の研究。本稿では正規化の六つの仮説を扱う。2026-12-26 の作業ツリーでの結果。

**Yuta.Decision.Total の型推論、変換、環境監査、要求判定に必要な正規化を、内部燃料と再試行のない一つの実装に切り替えた。** 旧 Yuta.Term.norm は削除した。深さ制限付きの computeAt は同じ評価規則を使う。Surface の全入力と消去後の実行まで同じ全域関数にする主張には反例がある。

| 仮説 | 判定 | 根拠 |
|---|---|---|
| a　判定器と独立に正規形を定義 | 成立 | Normalizes、uniqueNF、Raw.stableLoop、LayerTests |
| b　旧 norm に依存する主要定理を移行 | M1 の主要経路で成立 | reaches、resolvedNormal、expandedNormal、canonicalResult、noEmpty。UK3 の定理も到達性または computeAt に移行した |
| c　内部燃料と再試行のない正規化 | SN が与えられた項で成立 | Direct.ready、wf、solve、agrees、nfSpec。実行時の評価・分岐・再構成に深さ予算がない |
| d　Surface と共有 | 検証済み環境で成立。全生項への無条件の拡張は反証 | normalizeTyped_iff、normalizeIn_iff、Raw.noRaw。現行 CLI 本体は未移行 |
| e　正規化器の交換 | 同一の宣言的契約のもとで成立 | interchangeable、replacementPreserves、replaceComparison。時間、メモリ、上限付きの失敗結果までは含まない |
| f　実行機械を消去後の計算として扱う | 全受理項で機械は値を返し、表示は一致する。全受理項の表示可能性は反証 | machineProjection、cannotShowAll、計算で Σ 型になる組の試験。実行機械を削除する根拠はない |

## a　「変化しない」と「簡約できない」の違い

[Conversion.lean](../../Yuta/Kernel/Conversion.lean) の Normalizes t u は Star t u と「Red u v となる v が存在しない」の論理積。Red は項の内部も含む一段の簡約。到達可能性と合流性から正規形が一意になる。停止性は存在を示す側に使う。

従来の StableForm は全到達先が元の項と等しいことを表す。自己適用 Ω は自分自身へ簡約する。他に到達先がないため StableForm を満たすが、簡約可能である。強正規化する入力では自己ループを noSelf で排除できる。この差を無視して未検査の項に StableForm を適用しない。

## b〜c　再試行を除く仕組み

[Direct.lean](../../Yuta/Kernel/DirectEvaluation.lean) では、次に必要な計算を Query として表現する。body は現在の問い合わせを一段だけ展開し、結果か、子の問い合わせとその結果を受け取る継続を返す。関数は引数が来るまで環境付きの値として保持し、未知の変数で止まる計算は中立な値として保持する。read の d は開いた束縛の数であり、停止用の残量ではない。

| 構成 | 役割 |
|---|---|
| old、test、unfoldOld | 証明用の参照。深さ制限付き経路の深さ n+1 の一段は、body 内の要求を深さ n で解いたものと一致 |
| Child、accessible | 親が成功する各深さについて、子が一段小さい深さで成功する関係。ある深さで成功すればその関係で Acc が得られる |
| ready | SN.below と Compute.ends から得られる成功の存在を、根の Acc に移す。成功する具体的な深さを実行時に求めない |
| walk、solve | 実際に選ばれた子だけを整礎再帰で処理する。継続に使う子の答えが任意の成功した旧計算と一致するため、後続の呼び出しの下降も正当化できる |
| Direct.agrees、Total.agrees | 同じ入力について computeAt が成功した全ての深さで、新しい結果との一致を保証 |

旧版は 1、3、7、… と上限を増やして先頭から実行し直した。新しい [nf](../../Yuta/Kernel/Conversion.lean) にはこのループがない。seek、nfFrom、computedFrom、seedIndependent は廃止した。Yuta.Decision.Total.nf の呼び出し方は維持した。証明の中では旧計算の成功を定量化しているため、理論の構築から深さという概念まで削除したとは言えない。呼び出しのたびに異なる証明を実行したり、証明から数値を取り出したりする処理はない。

従来 expandedNormal と canonicalResult が用いていた SN.halts → normStar → completeForm の経路を、直接得た正規形の到達可能性と、大域名が全て解決済みなら settled から normal が従う補題に変更した。大域名を保持する正規化と、定義展開後の正規化は入力が異なる。名前の展開を変換規則に勝手に加えない。

## d〜e　どの入口を使うか

| 入力の根拠 | 入口 | 成功が意味すること |
|---|---|---|
| SN t | nf t sn または certified t sn | 元の署名での正規形。certified は到達性と既約性も返す |
| Checked、文脈、項 | normalizeTyped | 文脈が形成されて項に型が付き、結果が正規形。資源の受理は含まない |
| Checked、要求、項 | normalizeIn | RequestOK と正規形の両方。予算を満たす |
| 未完成の宣言、任意の探索途中の項 | 一律に nf へ渡せない | 型が付く断片では先に型を検査。仮定の正当性が必要な場合は別途証明する |

[EnvironmentAudit.lean](../../research/EnvironmentAudit.lean) に二つの入口と必要十分性を置いた。使わない線形変数を一つ持つ文脈で定数を与えると、normalizeTyped は成功し、normalizeIn は失敗する。Ω はどちらでも拒否される。Raw.noRaw は全ての Expr に必ず正規形を返す関数の存在を否定する。失敗を返せる型検査器や途中で中断できる共通の評価方法まで否定するものではない。

[NormalizationContract.lean](../../research/NormalizationContract.lean) では正規化器の型を同じ契約に固定し、関数外延性で二つの実装が等しいことを示した。そのような実装を引数に取る純粋な利用側では、置換しても結果が等しい。入力の展開方針、資源判断、失敗の扱いまで違う二つの処理系の一致をこの定理だけからは導けない。

## f　同じ項を渡すだけでは実行できない

以前は、実行機械の表示が nf の結果を payload に射影したものと一致する定理も M1 の環境で持っていた。今の `Surface.Machine.runs` は [1つの文脈](one-context.md) の項についての定理で、M1 の環境への定理は外した。型の宇宙は受理されても消去され、機械に表示可能な結果がない。

さらに、N を自然数の族、S を二つの線形な N の組の型とする。型注釈を S の代わりに (λ A. A) S と書いた組を試した。判定器は型を計算して組を受理する。旧生成器は注釈が構文上 sigma でないと失敗した。現在は型検査が確認した組の型を使って直接命令を作るため、元の組でも核の計算結果と一致する（[試験](../../Tests/OneMachine.lean)）。これは核項を直接与えた試験であり、同じ項を現行の表層が出力することは前提にしていない。

次に調べるのは、型付け時に確定した組のモードや分岐の配置をコード生成側に渡し、実行時に残す部分を正しく取り出す定理である。全プログラムを先に正規化すればよいとは限らない。計算量が変わり、元の使用量と簡約後の使用量も変わり得る。

## 再現

```sh
lake build Research
lake build Yuta.Surface.Versions research.NormalizationContract
lake env lean -DwarningAsError=true --run research/tests/SurfaceAuditProbe.lean
```

- [DirectEvaluationTests](../../research/DirectEvaluationTests.lean) は五つのモード・二つの呼出しモード・32 入力から受理された β 192 件、再帰除去 80 件、添字付き Vec、大域名、開いた除去と組分解、束縛下、計算される組の型を比較した。期待値、computeAt 1024 と一致し、試験対象で再正規化しても同じ結果になった。1024 は深さ制限付き経路との比較用にだけ指定した。
- [生成 C の検査](../../research/tests/m1_audit_paths.py) は旧 accept から旧監査を検出する対照を残し、nf、normalizeIn、normalizeTyped、audit、accepts、addFamily、addGlobal、checkIn から Direct.solve の展開先を検出し、旧評価器・再試行への参照を調べる。間接呼び出しまで網羅する証明ではない。
- [Surface の試験](../../research/tests/SurfaceAuditProbe.lean) は Format の二実装、Count、Queue の二実装で引数型と呼び出し結果を両経路で照合する。入力を読む処理、原文照合、比較用の旧計算と CLI 実行、機械、payload には依然として上限がある。本番の Surface.normal、探索、旧 UK2 の入口は変更していない。
- 停止証明は物理メモリ、スタック、実行時間の上限を与えない。Plan と継続の割り当てを含む性能は別途比較が必要。
