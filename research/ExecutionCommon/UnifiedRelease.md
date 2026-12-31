# 命令直後と束縛の出口を一つの実行にまとめる

研究用の入口は UnifiedRelease.build → generate → Plan.run。
外側の束縛の生成と評価には BindingRelease.checkAt / evaluate を使う。
束縛の値と ScopeCode は新しい順で揃え、既存の Blocks は
`bs.map LocalRelease.Issued.plain` で渡す。例は UnifiedReleaseTests.trial。

## 一度の生成で残す情報

`Source.gen : Renaming → Output` を一回適用すると、解放指示を含む計画
`schedule` と、結果を先頭に加えた文脈上の `support` が得られる。環境の読み取りには
`schedule.body.uses` をそのまま使う。従来の `ask` と `fresh` はこのマスクの
末尾と先頭を読む射影になった。`Output.rights` は読み取りと依存を `ReadSub.Need`
として既存の代入定理に渡す。詳しくは [DirectAfter.md](DirectAfter.md) を参照。

型検査の各規則は `Fused.Algebra.generators` と同じ引数・分岐の畳み込みを使う。
引数では子の計画と結果の依存を同時に集め、分岐の読み取りは各本体のマスクを使う。
`Source.valid` の命令、依存、新規性の証人は命題の中だけに存在する。
外側の束縛を扱う `BindingFlow` と本体の両方が `BindingFlow.returning` を使う。
`issued` は、構築の保証がある結果の番地が評価前の確保履歴に含まれないことを示す。

`outputs` は同じ `Paid` に対して結果の依存、逐次命令の消去、任意の深さの
仕事列の消去を同時に保証する。`transfer` は `Stock` と共有可能な値が個別の
移動権を持たないという前提の下で、読み取りマスクを線形な権利の分配に結ぶ。
`order` は各仕事が独立したストアを持ち、各仕事内の順序とステップ数を保つ
二通りの実行が、失敗も含め同じ状態を返すことを示す。共有ストア上での
並行解放や、開いた式の各仕事に入力を配置する処理は対象外。

## 解放の順序

1. 本体の検査で UnifiedRelease.target を使う。
   命令に付く after と、返り値に引き継ぐ読み取り権が得られる。
   BindingRelease.issued と StockRoute.routes から出口の候補を絞る。
2. PaidCode.run が命令を実行し、freeTop と領域回収を行う。
   コードが残ったまま実行上限に達した場合は none を返す。
3. 出口で束縛位置を保存した値の番地に変換する。pending は候補ごとに
   Pop.get で行の有無を確認し、残っている行だけを一度ずつ解放する。
   共有印や参照数は使わない。リスト実装なので行の検索コストはかかる。

## 証明の境界

- certified は Funded の下で compile の成功を Spends と Paid に結ぶ。
  projection は after を外すと BindingRelease のプログラム、スタック、
  候補位置が一致することを示す。reference は証明専用。
- opEq と replay はブロックに飛ぶ場合も含めて命令を対応付ける。
  実際に到達する freeTop で解放後も必要な値を読めること（Sites）が前提。
  typedSites は各地点の型、代入、Points、Flow の保存則などが揃えば
  LocalRelease.safe でこの前提を満たせることを示す。
  全生成コードについて TypedSite の証拠を自動構成する証明は残る。
- checked は Ready、BindingRelease.Valid、Sites の下で、十分な実行上限での
  簡約結果との対応、ヒープ整合性、所有権、全候補の不在を保証する。
  exitSafe は実際に残った候補に Uniqueness.freeRegion を適用する。
  unique は成功した結果が実行上限を増やしても変わらないことを示す。
- 論理番地は単調に発行する。同じ番号を再利用する実装には世代の区別が必要。
  外側の束縛を作る途中は従来どおり先行する束縛を保持する。
  その段階と外から渡した plain ブロック内には即時解放を追加しない。

## 名前を減らすときの解放責任

本体が y を返すとき、外側の x は項にも期待型にも現れない。
y が x の別名なら x の箱は返り値に残り、y を別に構築した場合は
古い x の箱を出口で返せる。この二例は `UnifiedReleaseTests.scenario` で比較できる。

[ScopeProjection.lean](ScopeProjection.lean) の `endpoints` は、名前の部分的な
振り直しを既存の `ReadSub.Sub` で表す。`projectCover` は残したスロットの
対応から読み取り経路の被覆を移す。`projectExit` は `use` と `ask true` が
残した位置で一致し、省いた位置でともに偽なら、`generate` の解放候補の列が
順序も含めて変わらないことを示す。振り直しは経路の終点にだけ適用し、
`BindingRelease.issued` は元の束縛列から取る。経路が空になった候補にも
解放責任がある。[回帰テスト](ScopeProjectionTests.lean) では別の名前の
フィールドを経由して残る箱と、全経路を失った箱を区別する。

[検査文脈の縮小](../../docs/kernel/one-context.md) はソース上の名前と展開後の
変数を扱う。参照カーネル上のこの定理に必要なスロットと読み取り要求の対応は、
任意のソースに対して自動では得ていない。通常の実行経路には追加しない。

## 再検証

Yuta.Surface.Runs と Yuta.Surface.Memory をビルド済みの参照カーネルを使う。

```sh
sh research/ExecutionCommon/check-unified-release.sh /path/to/kernel
```

テストは出口候補と実際に残る候補を区別する。新しい値を返す閉包の例では
候補 [1,0] のうち 1 は適用時、0 は出口で解放され、結果 2 が残る。
共有値を返す閉包の例では 1 は適用時に消え、0 は結果として残る。
空の外側スコープでは六つのモード、分岐、再帰で LocalRelease と
返り値と残存行番号を比較する。`sameCuts` は分割深さ 0、1、2、8 で、
各仕事の入口と全ブロックの命令・解放指示を LocalRelease と照合する。
