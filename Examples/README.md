# 例

どれも今の `yuta` で検査できる。ファイルを1つのプログラムとして並べて渡す。

~~~sh
.lake/build/bin/yuta Examples/Queue/Spec.yuta Examples/Queue/Chain.yuta Examples/Queue/Client.yuta
~~~

## 初めに読む

| 例 | 内容 |
|---|---|
| [CopyCost](CopyCost/README.ja.md) | リストの複写。答えの正しさに加えて、読み書きの回数と出力セルの数を仕様に書く([実装](CopyCost/OnePass.yuta)、[証明](CopyCost/Proof.yuta)) |
| [Format](Format/Spec.yuta) | ヘッダーの更新。仕様1つに実装が2つ([Direct](Format/Direct.yuta)、[Rebuild](Format/Rebuild.yuta))、書きかけが1つ([Draft](Format/Draft.yuta)) |
| [Queue](Queue/Spec.yuta) | 中身を隠したキュー。2つの実装、使う側、状態の移し替え([Move](Queue/Move.yuta)) |
| [Desk](Desk.yuta) | 1回だけ使える値と、何度でも使える値 |
| [Generic](Generic.yuta) | どの型にも使える関数と法則 |
| [Words](Words.yuta) | よく使う書き方 |

## 部品と交換

| 例 | 内容 |
|---|---|
| [Loans](Loans/Spec.yuta) | 本の貸し出し窓口 |
| [Shelf](Shelf.yuta) | 長さの決まっていない棚の上を動いて貸し出す |
| [Bounded](Bounded/Spec.yuta)、[History](History.yuta) | 置き場所の数が決まったキューと、操作の列 |
| [Policy](Policy/Spec.yuta) | 仕様が選択を残し、実装が選ぶ |
| [Box](Box/Spec.yuta) | 法則だけで知られる入れ物 |
| [Machine](Machine/Spec.yuta)、[Switch](Switch.yuta) | 状態を持つ部品と、操作の列についての法則 |
| [Outside](Outside/Tool.yuta) | 外の世界とのつなぎ目。どの道具もこの Spec を埋める([文書](../docs/surface/outside.md)) |
| [Copy](Copy/Copy.yuta)、[Wc](Tool/Wc.yuta)、[Grep](Tool/Grep.yuta) | その道具。ファイルの複写と証明、行と語の数、語のある行 |
| [Notes](Notes/Spec.yuta) | 本人のノートだけを読む。要求に番号を振り、遅れて届いた応答を無視する([証明](Notes/Consequences.yuta)) |
| [Guarded](Guarded.yuta)、[Handler](Handler.yuta) | 許可の要る操作と、相手に頼む操作 |

## 証明の書き方

| 例 | 内容 |
|---|---|
| [Laws](Laws.yuta)、[Count](Count.yuta)、[Traversal](Traversal.yuta) | 帰納法と、1回だけ使う値についての法則 |
| [Pairs](Pairs.yuta)、[Nest](Nest.yuta)、[Deep](Deep.yuta) | 互いに参照する型、入れ子の型、深い再帰 |
| [Lex](Lex.yuta)、[LinearMerge](LinearMerge.yuta) | 2つの引数を順に見る再帰と、資源のリストの併合 |
| [Indexed](Indexed.yuta)、[Large](Large.yuta)、[Local](Local.yuta)、[Reach](Reach.yuta) | 値について語る型 |
| [Sort](Sort/Spec.yuta) | 部品の法則だけを使う証明 |

## 言語の処理系

| 例 | 内容 |
|---|---|
| [Lexer](Lexer/Spec.yuta)、[Parser](Parser/Spec.yuta) | `yuta` 自身の字句解析と構文解析 |
| [Compiler](Compiler.yuta)、[Codegen](Codegen/Spec.yuta)、[Frame](Frame/Spec.yuta) | 式のコンパイラ、コード生成とその証明 |
| [Data](Data/List.yuta) | ほかの例が使う型と法則 |
