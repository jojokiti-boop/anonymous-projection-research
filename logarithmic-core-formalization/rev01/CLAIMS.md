# F6Core02　主張対応表

最終稿は paper/StrictIncidence.pdf。旧稿の節番号を維持して §13 以降を加えた。§1–12 の証明に直接関連する補足と有限検算を notes・controls・certificates に収録した。下表の Lean 名は原則 F6 以下。ソースの仮定と依存を確認する際は proof の定理文、verification/INDEPENDENT_REPLAY.md、certificates/axioms.tsv、certificates/paths.tsv を併用する。実行ログは手元で再生成できる。

| 論点 | 英文 | 証明と対応 | 仮定・到達点 |
|---|---|---|---|
| 一行削除 | §2,15 | Deletion.lean の deletion, deletion_mobile | 無限基礎体上独立な節点、有限個の相異なる多項式から、残る一致を守り各次数を上げない乗数を構成。係数の節点依存を許す |
| 採用列と先頭項 | §3–4 | Scan.actual_scan, column_cap, prefixFree, count_dominates | 実際の制約列を走査。同点の全列、零ピボット、全正しきい値を含む |
| 次元差と二つの評価写像 | §15 | Space.finite_space, jump, shift_mem, pair_count, rank_pair | 有限次元性、次元差、核への単射。旧稿の商空間による恒等式は通常証明のまま |
| 主小行列の不足と行予算 | §3,15 | Scan.principal, triangular_budget, actual_budget | 三角列、制限した像、全行の零化次数上限をつなぐ。個々の根の単純性は不要 |
| 順序次数 | §11 | Restart.escape_of_messages, ordered | 相異なる入力と採用列の独立性から全順序の上限を証明 |
| 動く最小値 | §4,11 | Restart.prefix_min, restart_deriv, envelope_bound, envelope_end | 選択された一枝の勾配で十分。旧稿 §7 のシフトの連続性の再構成自体は通常証明 |
| 階数飽和 | §11,13 | Pairs.size_bound, sharp_prefix, saturation, reverse_count, all_ladders, Scan.size_max | 代表への辺を通す因数分解で上界を証明し、独立列の飽和から二点以下のブロック、全対の一致回数、D の共通値を導く。補間による完全な階数等式を仮定しない |
| 係数による等号排除 | §13 | Saturation.ladder_pow, binomial_coeff, finite_equalities, no_flat_flow, Restart.rank_ladder, Scan.via_rank | 各走査での選択数が一致することから全枝に飽和を伝播。Seal.lean で実際の条件を充足。strict_of_saturated 単独は条件付きの比較用補題 |
| 解析性による等号排除 | §14 | Restart.flow_analytic, flat_branch, no_flat, strict_ladder | 独立接続。全枝同サイズという前提は不要 |
| 実際の局所入力 | §11–16 | Geo.moment, rank_moment | 任意の独立節点の上の任意の有限多項式集合。前者は Profile と解析的厳密性、後者は階数経路の厳密性。人工的に Profile や RowBudget を渡す必要はない |
| 変形と兄弟対 | §12,16 | homotopy_embedding, Geo.clear_common, leading_match, first_exists, pair_cap, sibling_cap, charge_subset | 分母を同時に払い、各節の最初の相違だけを使う。兄弟対の上限と一致行の包含を入力から導く |
| 不均等分岐 | §12 | Geo.sibling_floor, fiber_bound, split_gap, lift_strict | 可変底は有限集合の帰納。個々の子の下限を使い、単点の寄与1も含む |
| Certified の実在 | §5,16 | Geo.certify_subtree, certify, track_image, real_certificates, separate_certified | 旧リスト型の証明書を構成。元の実点の接続行リストと葉が順列同値。底2の経路で no_collision を適用 |
| 実特殊化・量化 | §16 | generic_projections, Geo.specialize_mass, strict_generic, rank_generic, simultaneous | 各固定パラメータで両証明を使用可能。simultaneous は一つの非零多項式が全サイズ・入力・実パラメータに共通。上限を固定してから多項式を取る |
| 入力の多重度と分離 | §5,12,21 | Geo.separate, prefix_average, separate_rank, separate_strict, separate_dyadic, separate_certified | 実多重集合の長さ n、全行の像の多重集合が等しいときの一致。前二者の可変底経路では数値条件を仮定。底2は自然数のべき比較。ソートと多重集合の同値および天井の対数表現は通常の読み替え |
| 数値条件を含む具体例 | §12,21 | Geo.sample, half_boundary, CertTest.certified_boundary | 各々 (k,n,m)=(2,12,9), (3,8,12), (2,2,4)。sample は三項で比較。最小方向数の主張なし |
| 最適化 | §17–20,22 | optimal.py, verify.py, extra.py, check_extra.py, continuous.py | 解析は通常証明。最初の成功・不成立の有限被覆は独立な整数演算。実数コストの囲い込みは有理数による一実装 |
| 追加の階数不足量 | §23–24 | rigidity.py, rigidity.json | 通常証明。三角形と4点の小行列式、退化、特殊節点、6点までのグラフを検算。Lean 主経路の仮定には含めない |
| 先行法からの含意 | §8–10,21 | notes/literature.md およびnotes/prior.md | 公開原典との比較。特定の機械的な導出の成否と新規性を区別 |

## 形式証明の読み方

証明を与える補題の局所仮定は、その補題を呼ぶ上位定理で解消される。Kraft.lean 冒頭、各モジュール単位の notes などで条件付きとされる範囲は、当該ファイル単独での範囲である。最終的な定理は Finish.lean、Certify.lean、Seal.lean にある。元の整数設計・欠測・重みはこの検査の対象外。

動作確認用の CheckTrace.lean は Lean の定理の型と値に現れるプロジェクト内定数を走査する。生成された補助名も含む。これは証明のカーネル検証とは別のメタデータ検査である。paths.tsv はこの到達関係を4終端について抜粋する。rank と strict は共通の幾何・予算・最小値理論を用い、厳密性の段階では他方の核心補題を参照しない。dyadic は moment の連言の一方を取り出すため、依存グラフ上は解析経路も含む。certified は独立に旧木の消費側と接続する。
