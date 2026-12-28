# 等式の `match` を、照合、law-value、`type A -> B`、one-filling を合わせた版に載せる

前の回は [PROOF18](MeaningRereadEquationMatch.md)。Codex の利用枠が切れたので、この回は Claude が書いた。新しい定理はなく、前の定理の文も変えていない。

## 変えたこと

- 以前の語 `inject`、`absurd` のための案内の文をなくした。2語は普通の名前で、宣言がなければ知らない名前として断る。
- yuta で書いた構文解析が、パターンの `refl` を読む。候補の差分は文法に `Eat(Own)` を足していたが、`Yuta.fits` に `Own` の行がなく、証明は通っても `refl` を1つも読めなかった。行を足した。証明は「文法どおりに読む」ことを言うので、文法そのものの抜けは Lean 版との比較(`Tests/OneParser.lean`)でしか見つからない。
- 穴を埋めたものが元の型に戻って参照する場合(`data T { L; Nd(F[T]); }` の `F` を `F(A, A)` で埋める)に、one-filling の直しと等式の枝が持つ limits-3 の直しが打ち消し合い、正しいプログラムを断っていた。limits-3 は「先に作った関数を取り込めなければ、ここで読み直す」形で、one-filling の後は、違う型のまま取り込めてしまっていた。`linkType` が、取り込む型とここにある型の組み方(`sort` の長さ)の違いを見て断り、読み直しに回す。
- `follows` は、one-filling の `Stated` と、等式の枝の「片方にしかない名前は `it has no g` と言う」を合わせた。

## 足した試験

- `Tests/OneParser.lean`: `refl`、`refl(x)`、`(refl, a)`、`S(refl)`、`M.refl` のパターンと `let refl = e; t`。
- `Tests/RoundTrip.lean`: 無作為のパターンに `refl`。
- `Tests/SourceGaps.lean`: `absurd` と `inject` という名前の関数と引数。宣言がなければ断る。
- `Tests/one.py`: 型の違う2つの版で、`match e { refl => … }` を本体に持つ関数と法則を `compare` と `exchange` に渡す。`refl` に版の番号は付かない。

## 残り

- `match S@2.Zero(I@2.X) { … }` のように作ったばかりの値をその場で `match` すると、検査は通るのに照合が `Zero was not translated for these fields` と断る。main ea4ffc28 でも同じ。
- PROOF18 の時間(旧版の1.21倍、目標は1.1倍)は測り直していない。
