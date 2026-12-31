# 束縛ごとの解放権を静的に割り当てる

研究用の入口は StaticRelease.build → auto → Plan.run。
build の引数は外側から、auto の文脈と束縛列、run の保存値は内側から渡す。
同じ型付き環境を使う例は StaticReleaseTests.trial にある。

## 決定のタイミング

1. 型検査の WalkWith.Target で ReadSub と decide を同時に解釈する。
   変数を直接開く適用（実行時引数なし）と対の分解では、LocalRelease の
   decideAfter が freeTop を選んだときに Head.opens j を返す。
2. BindingRelease が発行済みの束縛から、返り値が読み得る箱を除く。
   auto は最内側の線形束縛、使用あり、生成された先頭二命令が
   load 0 と箱を開く命令という条件を確認する。残った候補に 0 があれば
   その権利を即時解放に渡し、出口の列から取り除く。
   条件が揃わないときは全候補を出口に割り当てる。
3. 実行器は選ばれた場合だけ二命令後に保存した束縛値の番地を解放する。
   残りは OriginDrop.run で評価し、成功後に出口の権利を一度ずつ使う。
   解放先を決めるための生存確認も、実行時の共有印も使わない。
   抽象ヒープの通常の読み取りと、行を削除するリスト操作は残る。

## 安全性

- partition と exclusive が即時と出口の和が元の候補の並べ替えであり、
  元の番地が重複しなければ双方を通じて重複しないことを示す。
- newest は Born.here と選択規則から、先頭の所有者以外の束縛が
  その箱より古いことを導く。箱自体がヒープ末尾にある必要はない。
- direct と openBelow は線形 load が元のスロットを無効化し、
  開いた箱のフィールドも継続もその箱より古いことから非到達性を導く。
- autoAudit が局所条件を自動で証明する。compileSafe は Funded、
  検査成功、StockRoute.Ready と BindingRelease.Valid を前提に、
  十分な実行ステップでの簡約との対応、ヒープ整合性、所有権、
  出口候補全体の不在を保証する。個別の解放地点の証明は不要。
  低水準の execute に任意の Schedule を渡すことは保証の対象外。

## 適用範囲

この方式は一つのスコープ本体につき即時解放が最大一つ。
途中の Pop.reclaim とその他の freeTop を抑えるため、内部で作った一時箱が
UnifiedRelease より長く残り得る。全プログラムでの回収量の改善や全箱の
最終使用直後の回収は保証しない。分岐先や複数の解放地点を扱うには、
各継続に残る解放権の対応を示す必要がある。
論理番地は単調に発行する。物理番地の再利用は扱わない。

再検証にはビルド済みの参照カーネルを指定する。

```sh
sh research/ExecutionCommon/check-static-release.sh /path/to/kernel
```
