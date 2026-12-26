# 制限1　辞書式の再帰と、組の同時の再帰

**条件付きで外せる。** 複数の引数を枝の先頭から順に `match` する形を扱う。
`limits/programs/1-ack.yuta` と `1-merge.yuta` はそのまま通る。
`Examples/Lex.yuta` には両方の計算結果を調べる `refl` もある。
核と、ソースを独立に読む `Meaning` と `Reread` は変更していない。

## 先に落とした案

呼び出しごとに、どれかの引数が小さくなればよいとすると、次の関数が通ってしまう。
`f(S(Z), Z)` と `f(Z, S(Z))` を往復する。

```yuta
Library M {
  data N { Z; S(N); }
  fn f(a: N, b: N): N {
    match a {
      S(j) => f(j, S(b));
      Z => match b { Z => Z; S(k) => f(S(Z), k); };
    }
  }
}
```

`python3 Tests/lex_search.py` で再現できる。0か正かで分け、各成分を1減らす、保つ、1増やす遷移を試す。
両方が0なら停止し、0の成分は減らせない。初期値は各0〜4、どちらかが12に達するまで同じ状態の再訪を調べた。
無作為な10,000件で、呼び出しごとに成分を選ぶと674件を受理し230件で循環した。
全遷移で共通の順序を選ぶと444件を受理し、範囲内の循環は0件だった。
さらに全324通りを両方の `match` 順で書き、実際の `yuta` の合否をその順の辞書式判定と比較する。
これは有限の探索で、拒否の完全性の証明ではない。

`type` の部品と再帰の結果を枝によって使い分けるだけでも、直接の変換は失敗する。

```yuta
Library M {
  data B { T; F; }
  type R { E; C(R); }
  fn f(r: R, b: B): R {
    match r { E => E; C(t) => match b { T => t; F => f(t, b); }; }
  }
}
```

再帰した後は `keep` によって `t` が `index` となり、Tの枝で返せない。
直接の線形 `merge` も同じ理由で断られる。両方の負例は `Tests/one_limits.py` にある。
一方、元のリストと併合結果は同じ型なので、動機を型で分岐させる必要はない。
[手書き版](../Examples/LinearMerge.yuta) は内側の再帰の結果を `Request -o L` とし、
`Original` または `Merge(x, rest)` を1回だけ渡す。これで元のリストを組み直すか、併合を続けるかを選べる。
変更前の核でも計算できた。自動変換や、結果型が異なる場合の大きな除去は未実装。

## 変換と境界

- 外側の結果は変わる引数を待つ関数。次の引数を調べる枝で同じ `recurse` を使う。
  各 `RecSite` に、すでに調べた引数の位置とその枝の値を記録する。
  呼び出しでは、それらがすべて一致し、その段の引数が真の部品である結果だけを使う。
  名前の隠蔽や束縛の追加を扱うため、比較には枝の文脈での項を使う。
- 深い部品には既存の `Course` を使う。直接の部品で足りる `merge` にまで深い結果を保存した初版では、
  未使用の結果の書き換え4件を照合が見逃した。どれも核は拒否した。保存を省き、同じ試験で再検査した。
  また、別の枝の深い再帰を理由に `match b { _ => Z; }` を除去にすると、
  `b` が変数のときに計算が止まる。再帰の要否をその枝で調べる。
- 引数の順序はソースの `match` が決める。宣言の順と異なってもよい。任意の並べ替え探索、
  組リテラルを一度に開く再帰、部分式中の任意の `match` を内側の再帰にする変換は扱わない。
  `swap(b, k)` はどちらの順でも減少を保証できず、断る。これは停止する関数の拒否例。
- 添字付きの `V(n)`、3成分、内側の2段下、辞書式帰納法を試した。
  相互再帰は、外側の部品で別の関数へ移り、内側で自分を呼べる。
  同じ外側の値のまま内側の部品で別の関数に移る例は断る。
  その場合には内側についても複数の結果をまとめる必要がある。

## 証明の範囲

`Structural.structured` は計画が指す位置とその直後の2成分を調べる。
同順位では、第1成分が真の部品か、第1成分が元の大きさ以下かつ第2成分が真の部品ならよい。
`Program.ready` は関数の順位と `Prod.Lex Nat.lt Nat.lt` による帰納法を使う。
`Program.halts` と `Program.total` の主張も前提の数も変えていない。
`Tests/Certified.lean` では `ack(j, ack(m, k))` と書いた版で `total?` と
引数まで与える `applied?` を確認する。構成子で組み直した `S(j)` や `Cons(x, r)` の大きさは
`markOf` が追わない。指定の2ファイルそのものに対するソースの停止性や、変換全体の正しさの証明はない。


## 再現

```sh
export LEAN_NUM_THREADS=1
lake build yuta source-meaning
python3 limits/today.py .lake/build/bin/yuta
.lake/build/bin/yuta Examples/LinearMerge.yuta --run run 'C(Z,C(S(S(Z)),E))' 'C(S(Z),E)'
python3 Tests/lex_search.py
python3 -c 'import concurrent.futures as c, runpy; pool = c.ThreadPoolExecutor; c.ThreadPoolExecutor = lambda n: pool(1); runpy.run_path("Tests/one_limits.py")'
.lake/build/bin/source-meaning 4000
.lake/build/bin/source-meaning lex 4000 broken
.lake/build/bin/source-meaning holes 4000
lake env lean --run Tests/OneReread.lean
lake build Tests.Certified
```

`source-meaning 4000` は既存の試験に続いて、2成分の両方で呼ぶ関数を4,000件生成する。
その部分だけなら `source-meaning lex 4000`。乱数の初期値は1。
`broken` では読み手に渡すソースを保ち、変換側で内側の呼び出しの第1成分を元の値からその子に置き換えてから核の項を作る。
核の拒否や比較の省略を検出成功に数えず、各プログラムで計算の不一致と再照合の失敗を両方要求する。
`OneReread` はこれとは別に変換済みの核の項を直接変更する。

## 確認結果

- `today.txt` から変わったのは `1-ack` と `1-merge` の2件だけ。
  `one_limits.py` は受理146件、拒否148件が期待どおりだった。
  `lex_search.py` は648件中16件を受理し、巡回した326件をすべて拒否した。
- 通常の無作為試験は4,000件中4,000件を受理。305,456呼び出しと1,236等式で差は0件。
  固定例では1,680呼び出しと609件の法則を確認し、既存の比較対象外は18件。
- 仕様の穴を含む無作為試験は4,000件中4,000件を受理し、657,938呼び出しで差は0件。
- 辞書式を使う4,000件は全件受理。リスト2,030件、内側の2段下1,378件を含む。
  80,240呼び出しで不一致・省略とも0件。誤変換も全件が核を通り、48,977呼び出しで差が出た。
  意味の試験と再照合はそれぞれ4,000件すべての誤変換を検出した。
- `OneReread` は21組で1,727件を検出、影響のない変更42件、見逃し0件。
  このうち `Lex` は80件を検出、影響のない変更も見逃しも0件。
- `Tests.Certified` の `#guard` が通り、3定理の `#print axioms` は以下のとおり。

```text
'Surface.Reread.Program.right' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Program.halts' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Program.total' depends on axioms: [propext, Classical.choice, Quot.sound]
```
