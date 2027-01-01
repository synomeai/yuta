# yuta v5 でキューを差し替える

このキューは満杯になると、新しく渡された仕事を呼び出し元に返します。容量を 1 にして、通常の仕事を入れ、急ぎの仕事を入れ、最後に 1 件取り出してみます。

配布用フォルダを開き、そこにある `./yuta` を使います。リポジトリから試す場合は先にルートで `lake build yuta` を実行し、`sh Examples/Bounded/package.sh demo` で新しいフォルダを作り、`cd demo` してください。

## 1. 利用側の要求を固定する

- [Jobs/Payload.yuta](Jobs/Payload.yuta) で、キューに入れる型 `Page` を定義します。
- [Spec.yuta](Spec.yuta) は初期化、投入、取り出しの 5 法則を要求します。内部の格納方法は実装側が決めます。同じファイルの `PageFacts` は、加算や列の連結について実装に依存しない補題をまとめています。どの実装でも、この補題をそのまま使えます。
- [History.yuta](History.yuta) はその法則から任意の操作列への応答を証明します。
- [Jobs/Receipt.yuta](Jobs/Receipt.yuta) の `kept` は、どの 2 件を入れても、後の 1 件が断られ、先の 1 件を取り出せるという利用側の証明です。

```sh
set -- Jobs/Payload.yuta Spec.yuta History.yuta Jobs/Receipt.yuta
./yuta "$@"
```

`checked, open` は利用側の証明が仕様を仮定して通った段階です。まだ実装を決めていません。以下では同じシェルで `"$@"` にこの 4 ファイルを保持します。

## 2. 実装と証明だけを差し替える

```sh
./yuta --closed "$@" Line.yuta -- first 'Normal(Build)' 'Urgent(Ship)'
./yuta --closed "$@" Halves.yuta -- first 'Normal(Build)' 'Urgent(Ship)'
./yuta --closed "$@" Rotation.yuta Proof.yuta -- first 'Normal(Build)' 'Urgent(Ship)'
```

3 回とも次の応答になります。内側の `Stored` から順に読みます。

```text
Got(Rejected(Stored(Nil), Urgent(Ship)), Normal(Build))
```

[Line](Line.yuta) は列を 1 本、[Halves](Halves.yuta) は 2 本使います。[Rotation](Rotation.yuta) は折り返しを表し、[証明](Proof.yuta) が別ファイルです。これは論理的な容量制限です。物理メモリの確保量や処理時間の上限は保証していません。

## 3. 証明を外してみる

```sh
./yuta --closed "$@" Rotation.yuta -- first 'Normal(Build)' 'Urgent(Ship)'
```

このコマンドは 5 件の未証明の法則を報告し、終了コード 1 で止まります。試作中は同じコマンドから `--closed` を外すと、関数に必要な定義だけで結果を試せます。

## 4. 仕様からもう一つ作る

```sh
./yuta fill Jobs/Payload.yuta Spec.yuta > Generated.yuta &&
  ./yuta --closed "$@" Generated.yuta -- first 'Normal(Build)' 'Urgent(Ship)'
```

生成器には型と仕様だけを渡します。利用側の証明と合わせて再検査し、上と同じ応答が返ることを確認します。`fill` の探索には上限があります。候補が見つからない場合も実装不可能とは限りません。

自分で試すには [Jobs/Payload.yuta](Jobs/Payload.yuta) を別名でコピーし、`Spec Payload` と型名 `Page` を保って中身を替えます。たとえば [Payload.yuta](Payload.yuta) に替えると入力は `A B` と書けます。同じ名前のモジュールは一度に一つだけ渡します。

```sh
./yuta --closed Payload.yuta Spec.yuta History.yuta Jobs/Receipt.yuta Line.yuta -- first A B
# Got(Rejected(Stored(Nil), B), A)
```
