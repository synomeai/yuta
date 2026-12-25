# R4c　型変換付き検査器

**判定は候補への組み込みまで合格。** [検査器](../../../Candidate/ConvertCheck.lean) は R4b の規則を使い、入力 Code から得た raw のまま型付けの証拠を組み立てる。完全一致の Checker.check と注釈を整理する Elab.check は比較のため残す。既定のビルドはまだ切り替えない。

## 使い方

リポジトリで `lake build Candidate` を実行してから、次の Lean コードを試せる。予算は各型比較や公開条件の探索に適用する。

```lean
import Candidate
open Yuta Yuta.Pilot Yuta.Pilot.Checker

def onceArg : Binder := ⟨.exist, .linear, {}⟩
def idNat : Code := .lam .unrestricted onceArg .nat (.var 0)
def expected : Code := .pi .unrestricted onceArg .nat .nat

#eval (R4.Check.check 32 idNat).isOk
#eval (R4.Check.verify 32 idNat expected).isOk
example : R4.Valid [] (raw idNat) (raw expected) :=
  R4.Check.verify_sound (fuel := 32) (c := idNat) (expected := expected) rfl
```

| 入口 | 成功時の情報 | 証明 |
|---|---|---|
| R4.Check.check | 推論した型 A | check_sound から Valid [] (raw c) A |
| R4.Check.verify | 指定した型での受理証拠 | verify_sound から Valid [] (raw c) (raw expected) |
| R4.Check.project | 推論型と任意の実行項 | 実行項があれば project_sound から Valid と Projected |

型が付いても投影できないことがある。実行物を要求するときは project の成功と some の両方を確認する。Valid は閉じた文脈での型付けと線形要求の収支を含む。入力の注釈をすべて保持する構文木と raw は異なる。例えばラムダの呼び出し回数は検査時の導出に使い、raw のラムダ自体には残さない。

## 反例がどう通ったか

I を型の恒等関数とする。次の例では use の定義中で F の本体を知る必要はない。

```text
use(F) = λ x : F(Nat). x
latent = λ n : Nat. use(I)(n)
```

| 検査 | 結果 |
|---|---|
| 完全一致 | 引数型が違うため mismatch |
| 注釈の整理 | F を具体化した後に現れる計算が残り conversionRequired |
| 新しい型推論 | n を I(Nat) に変換して渡し、Nat → I(Nat) を推論 |
| 新しい期待型検査 | 本体の結果を Nat に変換してからラムダを閉じ、Nat → Nat を確認 |

矢印は線形引数、関数そのものは繰り返し呼べる。異なる二つの関数型を丸ごと等しいとはしていない。underLambda は実際にラムダであり、呼び出し回数・引数束縛・定義域が一致する場合に限り本体の証明を組み直す。文脈から受け取った関数変数に同じ処理はできない。

## 何を検査器に任せるか

- 先頭の β 簡約だけで関数型、依存対型、ソートを取り出す。比較は構文一致を先に試し、必要なら両側の先頭を計算する。viewMeet は両側が停止した場合に結果の一致と Meet が同値であることを示す。
- 正当な変換には両端の型形成が必要になる。推論側は regular、期待側は Π・Σ の形成や明示された期待型の検査から取得する。両端を共通の項まで進め、そこでソートが等しいことを agreement から導く。
- 対の第二成分は第一成分を代入した型で検査する。分解の本体では二つの束縛をまたいで期待型を照合する。対を作るときの注釈には構文上の Σ が必要。別名で包まれた対を受け取って分解する場合は先頭を開ける。
- 変換で線形要求を変更しない。共有できる位置に線形変数を渡す場合には、型が合流しても capture を返す。

## 確認した範囲

[回帰試験](../../../Tests/ConvertCheck.lean) の autoLatent、inferredLatent、compiledLatent は、同じ入力を自動検査した結果から Lean の定理を得る。手で構成した R4a の導出を検査器には渡していない。旧検査器との比較用32例で結果が一致し、変換を含む42例で予算32と128の判定・推論型・投影またはエラーが一致した。これは全入力の予算単調性の証明ではない。

outputUnique は予算が違っても両方が実行項を出せばその項が一致することを示す。execution は任意の有限の弱頭評価について、推論した型を保ち、投影先で対応する計算が存在することを保証する。verifiedExecution は期待型の検査と同じ入力の投影に成功した場合に、指定した型で同じ性質を保証する。

exhausted は探索の予算切れ。conversionRequired は同じ外形の型の内部など、今回の比較で扱わない差が残ったことを示す診断で、その型がより強い体系で等しいことまでは保証しない。一般の型変換、完全性、停止性、機械語との対応は未証明。R4d では不透明な関数・型族で残る制約と費用を調べる。

再現は `lake build CandidateTests PilotTests Yuta KernelTests`。研究用の証明モジュールを候補から参照する構成なので、配布向けに依存を分離する作業は残る。
