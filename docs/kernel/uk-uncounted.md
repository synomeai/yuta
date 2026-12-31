# 使用回数を数えない法則

2026-12-25、UK-H18。核の規則は変えていない。

## 結論

法則の証明は実行しない。だから、証明の中で資源を何回使っても、資源は複製されない。`yuta` は、使用回数の合わない証明を、何も消費しない検査でもう一度調べ、通れば受理する。

```text
law sizes(index t: Tape, index u: Tape): size(turn(t, u)) == add(size(t), size(u)) {
  match t { Blank => refl; Mark(r) => rewrite sizes(r, u); refl; }
}
law both(index t: Tape): (P(t), Q(t)) { (p(t), q(t)) }
```

以前は、`index` の資源の場合分けも、同じ資源についての補題を2回使うことも拒否していた。例は [Count](../../Examples/Count.yuta)。

## 仕組み

証明 `p : T` を、`Yuta.Term.infer` の `live = false` で推論し、型が法則 `T` と一致することを確かめる。`live = false` は、`index` の引数を調べるときに核が使うのと同じ検査で、使用量を0とする。

部品の検査 `Yuta.Metatheory.survey` は、この種の法則だけを `live = false` で推論し、ほかの定義は `Env.extend` で検査する。名前の一覧は [World.lean](../../Yuta/Surface/World.lean) の `World.lawOnly`。はじめは証明を定数関数の引数に包んで `Env.audit` に渡していたが、[UK-H21](uk-linking.md) で直接調べる形に替えた。

## 証明したこと

| 内容 | Lean の名前 |
|---|---|
| 監査に通った環境で、何も消費しない検査は、構築子のない型の閉じた項を受理しない | `Yuta.Metatheory.unspentConsistency` |
| 部品の検査に通れば、数えなかった証明にも法則の型が付く | `Yuta.Metatheory.surveySound` |
| 数えなかった証明を含む環境でも、つないだ後に、構築子のない型に項は付かない | `Yuta.Metatheory.Good.consistent` |

`sorry` はなく、公理は `propext`、`Classical.choice`、`Quot.sound` だけである([EnvironmentNormalization.lean](../../research/EnvironmentNormalization.lean)、[SignatureWeaving.lean](../../research/SignatureWeaving.lean))。

根拠は、型の判断 `Yuta.Metatheory.Judges` が使用量を含まず、強正規化と無矛盾性がこの判断だけで成り立つことにある。

法則の型が元の文どおりかは、照合(Reread)が見る。

## 残した検査

- **関数は、これまで通り数える。** 数えなかった法則を、関数の中から直接にも、別の法則を通しても使えない。
- **仕様の法則は、引数で分ける。** `once` の引数を持つ法則は、法則からだけ使える。その証明は数えなくてよい。それ以外の法則は関数からも使えるので、証明も数える。つなぐ部品によって使う側の合否が変わらないようにするため、証明ではなく仕様の型だけで決める。
- **共有の根拠は、ここでも要る。** `reuse` の束縛に資源を渡すことは、何も消費しない検査でも拒否する。
- **中身を隠した型の場合分けは、ここでも拒否する。** 隠した型は文脈の変数なので、数えなかった証明の中でも場合分けに型が付かない。

二つ目は新しい制限になる。以前は、仕様の `once` の法則を関数の中で使い、資源を消費して等式を得ることができた。今の例にはない。

## 反例探し

次はどれも拒否される。[Tests/one.py](../../Tests/one.py) に入れた。

- 隠した型の場合分けから `Z == O`
- 同じ値への再帰、場合の抜けた帰納法、互いに呼び合うだけの証明
- 補題を2回使い、一方で違う等式を示すもの
- 関数での資源の複製と破棄
- 数えなかった法則を使う `rewrite` を、関数の中に書くもの(直接、別の法則を通す、仕様の法則を使う)
- 関数から使える仕様の法則を、数えない証明で埋めるもの

`hole-order` の「合わせられる組」は、数えずに受理される埋め方が1組増えて、149から150になった。衝突する組は57のままである。

## 再現

```sh
lake build yuta Tests research.EnvironmentNormalization
python3 Tests/one.py
lake env lean --run Tests/OneReread.lean
```
