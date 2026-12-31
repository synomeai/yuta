# 型付けから得られる共有可能性と解放

対象は 9b559551 の Kernel/Memory。研究用の入口は `Ports.inspect` と `PortCut.execute`。通常の CLI は変更していない。

## 何が分かるか

`Ports.flag` は既存の `Generate.answer` で型を取り、正規形に `OneContext.copies` を適用する。`exactFlag` は任意の型付け導出に対して、その答えが `Copyable` と同値であることを示す。型推論と正規化の呼び直しは発生しうる。Lean の Prop にある証明を実行時に走査する必要はない。

| 対象 | 使う情報 | 証明 |
| --- | --- | --- |
| 引数 | 関数のモードと実引数の型。消去引数はスロットなし | functionIn, argument, callAt |
| 戻り値 | 本体の型、呼出しでは実引数を代入した余域 | functionOut, application, returned |
| 捕捉値 | 本体の reads と元の束縛位置。閉じた環境で Stock と照合 | functionsCapture, capture, actualCapture |
| ペア・データ構築子 | pairModes と行の modes。消去欄を除いた順序 | arguments, packLayout, introLayout |

モードと型の複製可否は独立。例えば線形に渡した Bit は型としては複製可能。ポインタについて `matchesSlot` が保証するのは箱の `shareAt` との一致で、他の参照が存在するという意味ではない。

開いた文脈の false は「この文脈では Copyable が成立しない」という答え。代入後にも false とは限らない。`instantiate` は印を保存する代入に対して正の方向のみを運ぶ。`PortTests.poly` の型引数を Bit と N に変えると恒等関数の実引数・戻り値の判定は両方とも true から false に変わる。未確定の型変数を一意とみなして解放してはいけない。

## どこまで実行に使うか

`Arena.detailed` は従来の証明が途中で得ていた Book、Points、Eval、Records、Path を残す。`Live.checkedDerived` から従来の checkedUsing も導ける。

`PortCut` は個々の inspect の結果を命令に付加していない。型付け済みの消去木を一度たどり、代入で覆らない条件を使う。once の関数、共有不可のデータ族、複製不可の子を持つペアやデータが対象。最後の条件は Grant の対偶による。変数・呼出し・分岐の結果は保守的に共有可能とする。関数本体や全分岐の内部も集計する。

評価器に渡す情報はプログラム全体で関数用の真偽値一つと、ペアの残存欄数 0・1・2 ごとの真偽値三つ。これは論理上の個数で、物理的なビット詰めは要求しない。app と split は該当する種類に共有可能な箱がない場合、elim は共有不可の族の場合に既存の release を呼ぶ。drop はこの規則では返却しない。専用の命令列走査、箱ごとの共有印、確保順の境界、GC、参照カウントを使わない。

- account と cover は Eval の相互帰納法により、適用先の本体を含めて要約が共有可能な箱を見落とさないことを示す。
- resultGuarantee は消去木の結果を複製不可と判定した場合、元の閉じた項でも flag が false になることを示す。
- spent と permit は対応する命令が権利を消費し、解放後も必要な読み取りが可能であることを既存の Flow.dead と Live.releaseIff から導く。
- success と terminates は結果の表現、所有権、Kernel との共通の正規形、十分な燃料で成功する条件を保証する。全ての不要セルの回収や実メモリの使用量の最適性は主張しない。

## 保守性の実測

PortTests と ShapeCutTests の passes = 0。数値は終了時の Store.rows の行数で、ピークではない。

| 例 | ShapeCut | PortCut |
| --- | ---: | ---: |
| oneCall | 3 | 4 |
| aliasTerm | 3 | 3 |
| twiceSplit | 5 | 5 |
| twiceCapture | 4 | 4 |
| higherReuse | 4 | 4 |
| branch 16 off | 3 | 3 |

oneCall の結果のペア 5 が参照するのは 4 と 2。消費した引数 Bit の 3 が余分に残る。幅 1 の一時ペアと once クロージャは解放済み。型による複製許可と、実際に複製経路があることの差がここで現れる。次の候補は、既存の SlotsOK が reuse を要求する位置だけを消去木から抽出し、Unique の最小の共有範囲の上界を狭めること。特に引数が戻り値や捕捉環境に流れる場合も含めて証明する必要がある。
