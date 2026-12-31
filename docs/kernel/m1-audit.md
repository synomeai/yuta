# M1-N5　空環境からの監査に固定上限は必要か

**閉じた環境なら、監査と要求判定の両方から固定上限を外せる。** 研究用の入口は `Yuta.Decision.Total.audit` と `Yuta.Decision.Total.accepts`。以前の `Yuta.Decision.Total.accept` と本番の `Yuta.Term.Request.check` は比較用に残している。未解決の外部入力を認める `audit false`、バッチ検査、実行機械、CLI の切り替えは対象外。

## 何を証明したか

Lean の名前は `Yuta.Decision.Total` 以下。環境は宣言を新しい順に格納するので、末尾側の証明を先に作る。

| 判定 | 同値になる条件 | 定理 |
|---|---|---|
| `audit d = true` | `Built d` | `audit_iff` |
| `accepts d q t = true` | `Built d ∧ RequestOK d q t` | `accepts_iff` |
| 証明付きの環境に型宣言を追加できる | `FamilyOK` | `addFamily_iff` |
| 証明付きの環境に大域定義を追加できる | `GlobalOK` | `addGlobal_iff` |
| できあがった環境を再利用する `checkIn` の受理 | 全環境を監査し直す `accepts` の受理 | `checkIn_iff` |

`Built` は型宣言と定義の各接頭部分で成り立つ条件、および共有可能な型の一覧の一致を記述する。旧監査の成功、ある燃料での検査成功、新監査の戻り値のいずれも前提にしない。`RequestOK` は [N3〜N4](m1-admission.md) の受理条件から環境の監査だけを切り出した残りである。旧監査と新監査が両方通る環境では N4 と N5 の全要求の合否が一致する（`agreesOnSharedEnvs`）。旧監査が成功した全環境で新監査も成功するという一般定理は未証明。

## ValidEnv と Built の違い

`Built.valid` は `Built d → ValidEnv d` を示す。これにより、`accepts_admits` は受理条件を `Built d ∧ Admits d q t` とも書ける。逆に `ValidEnv` だけを環境の受理条件とするには反例がある。

大域定義の本体を `Π (A : Type₀), Π (x : A), Type₀` とし、x に再利用可能という指定を付ける。型としての導出はあり、Π 型自体は資源を消費しない。ところが抽象型 A の値を複製できる証拠はない。`Trials.validityGap` はこの環境が ValidEnv を満たしても Built を満たさないことを証明する。さらに環境中のその定義を使わない要求でも、Admits が成立して新監査が拒否する例を `Trials.admitsAloneInsufficient` で示した。環境全体を検証する仕様では、この違いを残す必要がある。

## 循環をどう解いたか

[EnvironmentValidityPreservation.lean](../../research/EnvironmentValidityPreservation.lean) の `Foundation d` は、スコープ、宣言時の型導出、名前の一意性、大域型の形成、展開した定義の閉性と型付けを保持する。この証明から `Basis`（スコープ・一意性・強正規化）と `Schema` を導き、両方を持つ `Ready` を次の判定で使う。空環境ではすべて自明。新しい定義の本体は追加前の環境で判定する。新しい名前は過去の定義の意味を変えず、展開後も型を保つ。この二つが次の環境で強正規化を使える根拠になる。

実装は N1〜N4 の型推論と資源判断を共用する。内部関数の引数を監査成功の等式から、実際に必要な証明に一般化した。N4 の `acceptIn`、`accept`、`decideType` は従来どおり呼べる。追加 API は [EnvironmentAudit.lean](../../research/EnvironmentAudit.lean) にある。

### 再帰する型の扱い

子の後に別のフィールドがあると、型の検査中に「まだ登録されていない型の子」が文脈に現れる。単に古い環境で文脈形成を要求すると、正しい宣言まで失う。一方、完成前の型全体を使わせると、関数の引数側に自分自身を含む型を混入させ得る。

[Header.lean](../../Yuta/Kernel/Header.lean) では、古い環境で添字の型を確認し、構築子が空の仮宣言を一時的に加える。自分自身を参照できるのは専用の子フィールドの型だけ。格納型、子の添字、結果添字とその内部の分岐には新しい名前を直接書けない。[FamilyHeader.lean](../../research/FamilyHeader.lean) の `Permission` は元の登録情報を使い、透明な型の直接の子にだけ再帰的な許可を与える。

`forgetHeader` は仮宣言を使わずに導出を復元できること、`noForward` は古い環境で型の付く式がこの名前を直接含まないことを証明する。`row_iff` で行の検査条件と「古い環境の `Yuta.Metatheory.RowTyped` かつ共有などの `RowPolicy`」の両方向を示した。型宣言は大域定義より先に置くという既存の二段階を維持した。

### 資源と正規化

- 大域定義で使用する依存先は再利用が許され、両成分の使用量が予算に収まる必要がある。使わない線形定義まで消費する必要はない。要求の予算と大域の捕捉条件を区別した。
- `Built.dataExact`、`dataUnique`、`globalUnique` が登録情報の一致と重複の排除を示す。`sound` は型付け、使用量、予算、定義展開前後の強正規化を導く。`canonicalResult` と `noEmpty` は閉じた項が値に到達することと、構築子のない型には閉じた解を受理しないことを示す。
- [Conversion.lean](../../Yuta/Kernel/Conversion.lean) の `nf` は N5 当初、深さ 1、3、7、… で再試行した。現在は [直接正規化](m1-direct-normalization.md) に移行し、実行時の燃料も再試行もない。

## 反証と実験

[AuditTests.lean](../../research/AuditTests.lean) の `anyAuditLimit` は任意の n に対し、深さ n の Π 型を本体とする大域定義を新監査が認め、燃料 n の本体推論が成功できないことを示す。`oldAuditGap` は現行の `Yuta.Term.limit` に適用して、新監査に通るが旧監査が成功しない環境の存在を証明した。巨大な入力を実際に作る必要はない。上限到達は不正の証明にならない。

`lake build Research` で N1〜N5 の定理と実行例を再確認できる。N5 は期待値付き36環境、捕捉条件の200通り、増分構築と6要求を比較した。統合時に UK-H24 の型を返す分岐について5環境、偽造した再帰型と12要求を追加した。いずれも期待した判定を得た。旧監査との有限比較は一般の互換性証明とは区別する。

[Lean の依存検査](../../research/AdmissionLayerTests.lean) は Built の定義に検査器が混入していないか、新しい入口が固定上限付きの定義に依存しないかを検査する。[生成 C の回帰試験](../../research/tests/m1_audit_paths.py) は、旧 `accept` が `Env.audit` に到達することを対照に、正規化を含む8入口の参照先を調べる。固定上限付きの旧経路を検出する補助試験であり、間接呼び出しを網羅する証明ではない。実験タグは `archive/M1-N5`、UK-H24 対応と ValidEnv に関する証明は統合版に含む。
