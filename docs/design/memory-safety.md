# 所有権とメモリ安全性: 核の規則の調査

> 定理 A〜D を証明する前の調査の記録。`Yuta/Kernel/Memory/` の設計の根拠。

調査基準はこの clone の HEAD 935577b。以下の現行ファイルは特記しない限り Yuta/Kernel/ 以下、旧版の Lean ファイルは各 ref の research/ 以下。行番号はその版での先頭行。旧版は git show と差分で調べた。旧版のビルドや import はしていない。

## 旧版で保証した対象

* owner-erasure (fbc76661) の OwnerStep.lean:103,126,142 は局所操作の保存、古い鍵の拒否、移譲の排他性。OwnerWorld.lean:149 の run_preserved は Good と run 成功から保存を、184 の rejected_after_free は Good・解放成功・後続列成功から旧鍵で次の操作が失敗することを示す。OwnerBytes.lean:217 の agreement は長さ等の条件付きでバイト実装と模型を結ぶ。これらはヒープ番号・世代・所有者を持つ鍵の模型。任意の項の実行成功は前提から出ない。
* 同版でも OwnerKernel.lean:10–35 の accepted は実際の termR。checked_budget、checked_once、checked_lam は受理と place 後の Star、該当する線形スロットやラムダの形から Spends の量を得る。OwnerRoute.lean:75 の checked_perm、OwnerFlowProof.lean:127,160 の checked_flow_machine、checked_flow_ownership は構文を限定して VM に接続する。後者は Flow の受理、全スロット線形、LinearFields、n+1 個、十分な深さ、正のサイズ、指定入力 rooted n で、出力の root 一つ、鍵の置換と場所の Nodup、移譲列の成功・Coherent・内容保存まで。一般の閉項や自由な入力ではない（docs/heap-ownership.md）。
* ownership (4f252ba0) は上記 Flow 定理が OwnerFlowProof.lean:194。OwnerMatch.lean:101 checked_match_ownership は二つの空ルートの選択、両枝の LinearFields、全線形 n+2 スロット、深さとサイズを要求。OwnerAdmission.lean:154 ordinary_origin は非公開の族、SafeInput、ordinary 成功なら出力内のその節は入力由来。OwnerLinked.lean:117 linked_custody はさらに Built、linkAll 成功、TermOK、履歴成功、提供側の SafeInput と Backed、ロード成功から出力中の鍵の Owns と Custody を得る。発行元の一意性を受理だけからは得ない（同 docs:137–139）。
* 同版の ProofErase.lean:125 compile_correct はコンパイル成功なら EmptyAt と同じ深さの loadAt との一致。Automatic.lean:77 checked は Whole と Surface.Kernel.accepts から十分な深さで生成・再生に成功し、全深さで viewAt の成功結果が一致する。DerivedDemand.lean:150 certify は Budget から需要と残る義務の帳簿を作り、157 structural は Table、Shortcut、Built、TermOK、Frame と要求位置の一致の下で実行と観測を保存する。利用量が同じでも消去後の読みは異なる（docs/{proof-erasure,automatic-erasure,derived-demand}.md）。値の観測は物理参照数を観測しない。
* proof-erasure (5485eed2、4f252ba0 を含む) の ObligationCompose.lean:206,225,232 conservation、exactly_one、checked は注釈の収支。checked は実際の受理と Star から任意の深さで線形位置の各方針・経路の total が 1 になる注釈を与える。SinglePass.lean:117 exact_run は任意の深さで評価と追跡を一緒に走らせた結果が stamp に等しい。いずれも解放の実装ではない（docs/single-pass.md:7）。ReusableCapture.lean:92 definition_clean は NoRows、Built、Inputs、実行対象の ItemOK、isolated 成功の下で SafeInput と鍵なしを示す（docs/reusable-capture.md）。
* 同版の OwnershipPi.lean:95 apply_owned は Table、Arrow、Argument、周囲を含めた Unique を仮定して適用の型、十分な深さでの成功、Related と未消費分込みの Preserved を示す。FundamentalClosed.lean:53 checked は Whole、NoRows、実際の accepts から閉じたロードの Pure（保護鍵なし）。78 arrow は非線形引数、87 apply_pure は鍵なしの入力。FundamentalFlow.lean:54 fundamental は空モジュールの線形一引数 Flow の受理、NoRows、LinearFields から Arrow と鍵の移動。任意の線形関数への一般化は tests/PiBoundary.lean:18,24–54 の loaded、not_eventually、erase_index が阻む。手製の適合入力を使うと、組の左と右の関数内の添字読みから同じ鍵へ届く。二経路と二重解放は別の主張（docs/{reachable-keys,ownership-pi,ownership-fundamental}.md）。
* ZeroApply.lean:25 enter_erased は Holds と型の合う引数、実行重み 0 の場合。ZeroEntry.lean:68 checked は Whole、受理、通常の app、関数の Π 型と重み 0 から引数省略前後の観測一致。ZeroOwnership.lean:13 right_zero は TermOK と線形先頭を左に返す特定の組から右の実行量 0。40 fundamental はさらに NoRows、Frame、SafeInput、残りの鍵なし、生成成功、Unique が要る。97 higher も Arrow と Unique が要る（docs/{zero-argument,zero-ownership}.md）。全構文の消去ではない。

共通基点 bb3e4baa から現在まで Spec/Terms、Usage/Mode、OneContext/Module の該当規則は不変。OwnerKernel の議論は Walk.lean:961、Module.lean:69 で組み直せる。旧 OwnerFlowProof:6 と ZeroApply:1 の import 先 OneContext/Runs は削除済み。現在は Yuta/Surface/Runs.lean:1707,1721,1732 の runs、agrees、Surface.Kernel.runs がロードと表示を扱う。Machine.lean:genAt の通常 app は引数のコードも作る。旧版の VM 証明をそのまま現行のヒープ定理として使えない。現行 research/Ownership.lean:248,259 traceValid、neverRevived も Valid と操作列上の定理。research/UK35/Allocation.lean 冒頭と docs/design/allocation.md:5 の二つの外部資源の割当ても別途同一性を要する。research/ResourceOrigin/Equivalence.lean:120–153 と StructuralOrigin/Kernel.lean:95–102 の同値は判断・モジュールまで。

## 現行の規則から得られるもの

|基盤|規則|現行の定理と位置|前提|残ること|
|---|---|---|---|---|
|依存型|Types、Insts、Arms、Join と β・組・ι（Spec/Typing:24–51、Reduction:17–38）|Param.multiType (Parameters/Subject:589)、Built.safe (OneContext/Module:69)、Built.canonical (:155)、Value.function/pair/data (Parameters/Canonical:43–56)|multiType は Tidy、型と Star。safe は Table、Built、TermOK、展開後の Star。canonical の実引数は Table、Declared、Whole、TermOK で Built 自体は取らない|到達中のスタックと核の項の対応、読む箱の種類と欄数|
|依存型の計算|Red の SN と Par の閉包 Star|Param.strong (Parameters/Strong:206)、Declared.ready、rawSN (Parameters/Decide:56–58)、UK3.confluence (UK3/Parallel:241)、Compute.ends/correct (UK3/ComputeEnds:309、Compute:659)|Declared または Ready と Formed、Types。合流は同じ始点の Star。ends は SN、correct は computeAt 成功|機械の管理操作の停止、消去後の読み戻し。固定 limit の成功は ends だけでは言えない|
|量的型|Q の 0・1・多、飽和加算と乗算、成分ごとの D、実行≦論理。消える型構文は zero、引数は weight 倍|Rig Q インスタンス、addMono、mulMono、six (Usage/Grades:30–85)、erasedNoRuntime (UK2/Binder:58)、Admit.pays (OneContext/Paying:58)、Within.budget (UK3/IotaUsage:97)|非 live、または Ready、live な Admit、型、Pays と両側の Upper。Within は上限が 0,1 のとき等号 (:70)|量から実際の読み・捕捉位置を計算する消去器。OneContext/Erase:11,64 の erasePar は注釈だけを消す|
|線形性|Fits、Budget、Capture、枝の Bill|Fits.exact (Usage/Mode:61)、spentBill (OneContext/Rules:15)、Bill.pays (UK3/Linear:79)、withinCharge (UK3/IotaUsage:74)、Built.bounds (OneContext/Module:35)|上下限一致、枝の所属と Pays、または Table と Built。safe が簡約後にも Budget を供給|物理的な別名、環境・継続・箱を合わせた参照数、循環なし|
|複製可能性|Asks、Gives、Filled、Copyable、share|Copyable.sub/join (OneContext/Copies:201,206)、DataOK.pure、Tabled.pure/fields (OneContext/Copied:74,120,149)、Tabled.table (OneContext/Data:142)|置換の印の保存、または Tabled、Formed、Shown、構成子の Types、結果族の Copyable。table は Declared と Table を返す|閉包の環境、組の依存した右欄、実行時の複製元の型を対応させる|

UK2/Sharing:286,317 の run_eq、normal_eq、UK2/Reuse:57 の visit_eq は計算や変数写像の最適化の一致。ヒープ上の reuse の証明にはならない。docs/theory.md の区分と docs/principles.md:364 に従い、使用量と参照数を分ける。

## 反例と設計上の境界

1. 複製可能な many 関数 f を reuse で受け、組の左で線形恒等関数に f を渡し、右でも f を使う。左の仮引数はちょうど 1 回でも呼出時には右用の参照が残る。線形スロットへの移動で共有情報を消してはいけない。
2. Spec/Families:28–37,84–98,187 と Reduction:17 では、先頭パラメータの bits は false、stored の true は失敗。false は元の欄だけ、child の true は元の欄と再帰結果を渡す。前者は keep、後者は元の mode。linear なら元は index で値としての併用不可、結果は Fits により 0 回も 2 回も不可。erased は結果が論理 1、実行 0。reuse は両方を使え、結果の破棄・複製も許す。ghostReuse は実行しない。枝の期待型は once の Π 列。reuse の結果型を任意に複製できると仮定しない。実際の枝のラムダには Asks が要り、非複製の動機ならその束縛で拒否される。これを任意の簡約後の枝に接続する証明は残る。
3. Bill は外側の変数用。各成分で全枝 0 なら cost 0、そうでなければ全枝で直接量＋再帰重みの和が 1 なら 1、それ以外は多（Spec/Families:102–112）。Fair は 1 なら直接使う枝も要求する（UK3/Linear:10–14,34–36）。一回降りる枝での直接消費と再帰先での消費の二重計上、二つの線形再帰先への同時配布は通らない。選ばれない枝ごとに捕捉を複製してはいけない。非複製性の検査そのものは Bill にない。
4. Spec/Terms:25,53–89,146–151 で once は線形環境を持てる。many は論理成分で多を許す位置以外を捕捉できず、実行量も 0。Σ は consumes な両側を調べる。族は share の指定位置を調べ、FieldW と Tabled.fields が実引数代入後の有料欄を守る（Spec/Data:71–103）。Table は Ready、Plain、holes 空だけで share の検査は含まない。例えば share を some [] と称し once 関数の線形欄を持たせても Plain は child の印しか見ない。Tabled を使う。
5. **閉じたモジュールにも落とし穴がある。** ItemOK (Spec/Terms:193–204) は本体の自由変数に Reusable を要求するが、自身の型への Asks がない。空文脈の once 線形恒等関数を reuse の定義名にし、その名を線形二欄の組に二度入れられる。Gives は copied の時だけ、閉じた本体の Reusable は自明。名前を一度評価し参照共有すると非複製型の箱が二経路になる。さらにその名は many 関数から捕捉できる。したがって D には定義を place で展開して各出現で作る方針を採る。名前を共有する別案には追加の型条件か深い複製が要る。
6. live は linear と reuse だけ（Usage/Mode:38–56）。erased・ghostReuse は論理検査を残し、index・copied とともに実行引数、欄、捕捉から除く。pack は型を Join で Σ に合わせて物理欄を詰め、split は元の右が変数 0、左が 1 であることを保って再対応する。両方消えても組の箱は読める。型そのものは即値、型を計算する関数や live な型引数の受渡しまで一律に捨てない。Idle (Spec/Typing:19–21,38–51) はパラメータ数だけ lift した未使用のラムダ。given の index 引数を二重に渡しても実行欄は増えない。UK2/Compute:43,65–81 の消去前の feed、evalLayer とは観測で比較する。
7. Admit.redex は b.weight × 実引数量 ＋ 本体の tail、Fits は頭に課す。直接のラムダを箱にする必要も Capture 条件もない。place (Spec/Terms:98–112) は構文上の直接 β と定義を置換する。reuse で未使用なら展開後は 0 回、二出現なら二度確保し得る。線形でも二つの選択肢に一回ずつなら記述は二つ。さらに線形 x を once ラムダの本体で返せば、値渡しでは先に一回評価し、展開後は関数を呼ぶまで確保しない。線形 let の一回評価は規則から出ない。書かれた項を値渡しで実行する場合に明示的に決める性質。今回は展開後を対象とする。置換で新たに露出した app は通常の呼出しとして残り得る。
8. Whole がなければ未充足の線形変数そのものが受理されても閉じた値がない。Built がなければ例えば linear 名の本体を同じ古い線形名にして二名を各一度使い、名前の Budget を満たして展開後に二重使用できる。Table の closed がないと大域穴を排除する議論、Ready がないと保存・停止、Plain がないと shownBranch (OneContext/Evidence:367) の前提が欠ける。Admit に global 規則はなく、署名に穴があるだけで必ず失敗するとは主張しない。Budget (Spec/Terms:34) は Fits の上下両方を課す。linear は両成分ちょうど 1。未使用も拒否するが、確保した箱を返したり解放したりした証明は別に必要。

## 現行の検査器と機械での確認

Memory/Machine.lean:245–266 では空の署名から Module.push と termR を実行した。線形恒等関数は受理、同じ引数を捨てる本体と二欄に入れる本体は拒否、同じ二つの本体で引数を reuse に変えた対照は受理された。上記 5 の定義名を二度使う組も受理された。ここで確認したのは核の受理までで、定義を展開する機械の失敗例ではない。

同ファイル:194–241 は手書きの消去済み命令。tiny の 2 ステップ後は関数と一欄の組、3 ステップ後は組を解放し関数を取り出した状態、8 ステップ後には関数・組・構成子とも解放済み。aliasing の 5 ステップ後に同一番地を指す linear と reuse があり、参照数は 2。duplicated は検査を通さず排他箱への辺を二本与えた状態で、二度目の app が freedRead になる。解放待ちを重複させると doubleFree。種類違い、欄数不一致、未使用の閉包を捕捉ごと落とす例も確認した。

配置はスタックの先頭が次の引数や欄で、残りが継続の根になる。load は linear なら移動、reuse なら参照を増やす。未共有の箱は refs = none で、開くとその場で解放する。共有箱を開き他の参照が残れば、取り出す欄の参照も増やす。暗黙の消去や再帰は行わず、消去器が非 live の式を出力せず、必要な子でだけ再び elim を実行するブロックを作る。機械単独ではこの生成規則を保証しない。

## 第 2 段の命題案（未証明）

展開後の閉項を消去し、分岐先・関数本体をブロック番号にしたスタック機械を対象にする。以下は次段で定義する記号を使った Lean の署名。compile は型情報を再構成する部分関数、init は空ヒープ・空スタック、run は n ステップ（停止・失敗後は固定）。コード生成成功も証明対象に含める。

```lean
open OneContext UK2 UK3
namespace Yuta.Memory
variable {D : Fams} {items : List Item} {t a : Expr} {u : Uses}

theorem compiled (tab : Tabled D) (built : Built D items) (whole : Whole items)
    (ok : TermOK D (scope items) t a u) :
    ∃ p, compile D ((scope items).at_ t) = some p

variable {p : Program}
theorem safe (tab : Tabled D) (built : Built D items) (whole : Whole items)
    (ok : TermOK D (scope items) t a u)
    (gen : compile D ((scope items).at_ t) = some p) (n : Nat) (e : Fault) :
    run n (init p) ≠ .failed e

theorem agrees (tab : Tabled D) (built : Built D items) (whole : Whole items)
    (ok : TermOK D (scope items) t a u)
    (gen : compile D ((scope items).at_ t) = some p) :
    ∃ n h v w, run n (init p) = .done h v ∧ Star ((scope items).at_ t) w ∧
      (∃ k, ∀ m ≥ k, computeAt m ((scope items).at_ t) = .ok w) ∧
      Represents D p h v w

theorem noLeaks (tab : Tabled D) (built : Built D items) (whole : Whole items)
    (ok : TermOK D (scope items) t a u)
    (gen : compile D ((scope items).at_ t) = some p) {n h v}
    (stop : run n (init p) = .done h v) :
    ∀ i, LiveAt h i ↔ Reaches h v i

theorem ownership (tab : Tabled D) (built : Built D items) (whole : Whole items)
    (ok : TermOK D (scope items) t a u)
    (gen : compile D ((scope items).at_ t) = some p) (n : Nat) :
    let s := run n (init p)
    ∃ τ : Nat → Expr, HeapTyped D p s τ ∧
      ∀ i, Allocated s i → ¬ Copyable D.sig (marks []) (τ i) →
        RefCount s i = 1 ∧ Exclusive s i
end Yuta.Memory
```

Represents は核の値の形に合わせ、即値は消えた中身、組・節は live 欄、関数は捕捉を代入した本体と適用時の振る舞いで関係付ける。HeapTyped は割当て時の閉じた型とブロック・欄・根の型対応だけを記述し、参照数を条件に含めない。RefCount はスタック・解放待ち・全生存箱からの直接辺を重複込みで数える。Exclusive は数を調べず解放する表現。生存箱への辺数とカウンタの一致だけでは孤立した閉路が残り得るので、欄は古い番地だけを指すことも保存する。停止には核の SN のほか、核が動かない管理ステップの減少が要る。上記の消去器・関係・不変条件・定理は今段の成果に含めない。
