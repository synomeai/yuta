# 受理されたプログラムの意味と、呼び出しが要求するもの

> main に移すときに、ファイルを `research/` にまとめ、受理の関数が `build` 1つになった版(42dab919)に合わせた。本文の `built true` は、それまで別にあった診断の経路を指す。元の形はタグ `archive/C3-progress` にある。

2026-12-27。基準は 0f47e5f。[初回](MeaningAcceptanceClaims.md)の続き。本番の Surface、核、実行機械、受理条件は変更していない。下記は研究用の Lean 証明と、それを組み立てる検査器の結果。

## C3j の判定

「通常受理」から導きたい主張には量化の異なる三つの読み方がある。

| 主張 | 結果 |
|---|---|
| 未充足の Spec を含め、全入口が引数を受け取るたび値を返す | [counter?](MeaningAcceptanceProgress.lean) が Unconditional の否定の証拠を返した |
| 世界が閉じていれば Suits を満たす任意の引数でよい | [closedCounter?](MeaningAcceptanceBoundary.lean) が ClosedClaim の否定の証拠を返した |
| 要求を満たす任意の実装と、言語が正しく構成した任意の呼び出しについての保存 | `Assembly` が組み立てる呼び出しについて [acceptedAssembly](MeaningAcceptanceClients.lean) で証明。通常のリンクから葉の契約を自動で得ることは未証明 |

最初の例は Q.use_ が未実装の Q.get に処理を渡す。forward は任意の値 o について両者が o を返すことの同値を示す。blocked? は get に本体がないとき、任意の評価深さにおいて use_ に値がないことを示す。notAll は引数の個数が実際に 0 である入口を使い、空の引数列から矛盾を導く。独立な Q.own は Z を返す。get を Z と S(Z) で埋めた二つの受理済み世界では、use_ はそれぞれの値を返し、全入口の証明も成功する。

閉じた例は実際の M.force と M.identity の署名、核の型付け、入口、引数個数を使う。Suits が参照する At の関数節は、適用に成功したときの値を制約する。どの引数にも答えない数学的なクロージャ stuck もこの条件を満たす。force(stuck) は値を返せない。これは CLI が stuck を構成できるという意味ではない。実際の force(identity) は成功する。両反例は build と built true の双方で検査した。反例検査器が返す型は Shown (¬ ...) であり、試験ではその生成成功を #guard で確認する。検査器が none を返すだけでは何も反証できない。

## C3f　混合した law

[MeaningAcceptanceFields.lean](MeaningAcceptanceFields.lean) の field? は変数を基底として、一引数の同じ族の構築子を任意の段数だけ照合する。名前、実際のタグ、族のパラメータ数、行、フィールド型を確認し、原文の値の存在と At を同時に作る。mixedField は四つの引数を順に代入し、対の第2成分が等式の証明であることを検査して関数の対応を導く。Direct の専用規則を置き換えた。changed、三重の S、名前を変えた二重の B は成功し、異なる本体の世界への差し替えは失敗する。inject を変数名として隠す試みは予約名の検査で拒否された。

制限は四引数、最後の変数から作るデータ、等式の証明という形にある。任意の第1成分、分岐、高階適用、多引数構築子を再帰的に扱う翻訳証明は残る。全入口の停止証明にはまだ別の Certified が必要で、changed は部分正当性までである。

## C3g　クロージャと呼び出し側

[MeaningAcceptanceProgress.lean](MeaningAcceptanceProgress.lean) の closure_iff は、捕捉した任意の環境を引数で拡張した本体の停止と事後条件が、単引数クロージャの Arrow と同値であることを示す。closureAt はその環境での結果の存在と対応を関数の At に持ち上げる。capture は外側の値を返す例。捕捉するラムダを含むプログラムは閉じた呼び出しでも照合した。任意の構文から本体の証明を自動生成する段階は残る。

[MeaningAcceptanceClients.lean](MeaningAcceptanceClients.lean) の demand は引数列を右からたどり、各引数そのものに対して結果を要求する。空列では事後条件 R となる。任意の長さについて次を証明した。

- demand_iff によると demand が成立することは、原文適用が R を満たす結果を返すことと同値。
- weakest により同じ引数列と事後条件を保証する任意の Client は demand を含意する。
- Covered.exactDemand により、比較済みの世界、入口の評価、型に対応する引数を固定すると、この条件は原文の結果と核での対応、さらに核が同じ型で呼び出しを受理した場合の機械での対応を合わせた主張と同値。

この同値だけでは停止を判定できない。受理時に構成すべき証拠の内容を明確にしている。

## C3h　全入口の停止と保存

all? は CheckedWorld を入力とし、成功すると同じ World.written の AllEntries を返す。各入口で arity が実際の原文宣言の引数個数に一致し、signature に型が存在する。引数の対応 Suits と個数が与えられれば、呼び出しの結果型を一つ選んで、任意の位置について原文の結果と全観測深さの At が得られる。機械の Realizes には、核での呼び出しの受理とその結果型の対応が必要となる。まだ生成されていない型の具体化、任意の CLI 入力文字列、パーサー、表示全体は対象外。

実装は展開済み原文に対して Structural.findPlan を一度計算し、structured を検査する。Program.halts が順位と二つのサイズの辞書式順序による停止を供給する。初版は入口を名前から再選択して11組で成功した。最終版は Covered.resolves が既に選択した具体化とその型の対応をそのまま使い、Laws、Large、Box でも成功した。

| 既存の17組 | 成功した組 | 対象のリンク済みキー |
|---|---:|---:|
| cover? による部分正当性 | 17 | 190 |
| all? による全入口の結果の存在と対応 | 15 | 163 |

Deep は fib の Suc(Suc(k)) から Suc(k) への再帰が現行の計画に入らない。手がかりを使う照合で Indexed は成功した。Pairs は全入口が計画に含まれたが、展開済み原文での Reread.certify が失敗した。この2組にも cover? は成功した。追加試験で閉じた加算、small、lex、nested、byNumber、byLibrary と二つの get の充足が全入口で成功した。byItself は単発の照合まで。成功組数は定理の一般性の証拠にはならない。

## C3i　開いたまま保てる意味

Extends は以前に成功した Meaning.body の検索をすべて同じ宣言と実装元に保つ。Extends.steps では原文評価と適用について同時帰納法を使い、以前に得られた値は同じ深さでも得られることを証明した。新しく値が得られることは許す。Covered.afterLink はこの結果をリンク後の比較証明に渡す。以前の値がクロージャならその内部から新たな定義を呼べるため、任意の将来の適用が同一とはいえない。

Extends は十分条件で、宣言全体の一致を要求するため強い。通常の全リンクから自動的には得ていない。将来の C3j では依存する参照の対応を証明し、新しく満たす要求には実装の契約を与え、合法な引数を作る側の導出から demand を構成する必要がある。既存の受理に all? を必須化すると、正しいプログラムも落ちる。

## 手がかりを使う入口での合成

Clients の `acceptedAssembly` は、完成した任意の世界で、葉にある名前が `Provided` を満たすとき、`Assembly` で組み立てた呼び出し全体に `Trace` と `Live` を与える。葉では原文の契約と名前の評価、核の入口検査、項と型の対応を要求する。合成後の値や機械の実行は前提にしない。`acceptedClient` は開いた世界で得た名前の評価を `Extends` で移し、完成後の `Client` と `Suits` から適用の結果を得る。これらの前提を任意のリンクから自動生成する定理はない。

## 再現

```sh
lake build research.MeaningAcceptanceProgressTests research.MeaningComputationTests
python3 Tests/layers.py
```

[試験](MeaningAcceptanceProgressTests.lean)と[混合した法則の回帰試験](MeaningAcceptanceContractsTests.lean)を参照。主要な定理の依存公理は propext、Classical.choice、Quot.sound の範囲。
