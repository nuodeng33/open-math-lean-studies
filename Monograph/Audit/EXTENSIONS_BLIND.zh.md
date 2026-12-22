# 第一章独立复核 · 普通直线、34 权重图与开盒判据

**独立复核通过。** 检查提交 `1751021eb809241104698ed18dc1e690f37560d5` 的 `Monograph/Extensions`，目录树 `295c18bf747371cf13a5866599eb130a578932c8`。研究输入来自 `084c682fdabdd61b3dacb44b6bfecb195a22f322`。先读[直线结论](../../MultiplicationBudget/README.md#L105-L117)、[34 参数取样点的说明](../../MultiplicationBudget/README.md#L176)、三份 Python 原始程序以及原始 Lean 文件，再对照本包定义、证明及接入核心的接口。

## 一、穿过 \(X^{32}\) 的直线

[MultiplicationMonomialRays](../Extensions/MultiplicationMonomialRays.lean) 研究 \(\deg q\le32,\ q_3\ne0\) 和实际直线 \(p_t=X^{32}+tq\)。`exact_ray` 的 \(\delta>0\) 可以依赖 \(q\)，结论覆盖两种符号的所有 \(0<|t|<\delta\)。对 \(\deg q=31\) 且 \(q_3\ne0\)，`exact_ray_near_and_far` 还覆盖所有 \(|t|>R\)，其中 \(R>\delta\)。

逐项核对了以下环节。

- 在三次项锚点立方内，`raw_cube` 得到实际 `product20` 权重。`wire_add_low` 只改变读出权重 27、28、29，对应 \(1,X,X^2\)。因此 `high_cube_has_raw_weights` 只要求第 3 到 32 次的系数接近锚点。任意大的三个低次项可在末端恢复。
- 令 \(\kappa=-788978928213/70368744177664\)、\(\epsilon=2^{-26}\)，取 \(r^{29}=tq_3/\kappa\)。奇次根允许两种符号。对 \(Q=r^{-32}p_t(rX)\) 和 \(3\le i\le32\)，有 \(Q_i=\mathbf1_{i=32}+\kappa(q_i/q_3)r^{i-3}\)。三次项正好是 \(\kappa\)。用 \(1+\sum_i|\kappa q_i/q_3|\) 统一控制其余项，保证最高次系数到 1 的距离至多 \(\epsilon<1\)。逆缩放恢复实际 \(p_t\)，同时验证次数恰为 32。
- 远端以 \(t^{-1}\) 代入 31 次边界结论，再乘 \(t\)。这一论证没有覆盖中间的全部尺度。
- `exact_direction` 和 `no_omitted_open_cone` 作用于完整 33 个实单项式坐标。用三次坐标非零的方向 \(w_n\to v\) 与尺度 \(c_n=\max(n+1,2/\delta_n)\)，则 \(c_n^{-1} w_n\to0\)，相应方向的割线重标后趋于 \(v\)。这正是 `tangentConeAt_monomial` 的全空间切锥结论，不要求所有方向有统一半径，也未证明单项式处有完整邻域。

## 二、34 权重图的局部性

原始四次寄存器使用 \((X^2+p_0X)X^2\)。[Chart34](../Extensions/Chart34.lean) 将第二个因子的自由参数固定为零，保持初始其余参数，按第四至第六门左右因子互换重排，以八个自由读出权重结尾。`embedded_circuit` 对交换半环成立。`poly34_computed` 证明次数至多 32、计算长度为六。`grid34` 在节点 0 到 32 给出取样矩阵与真实单项式坐标的线性关系。

[MultiplicationRank](../Extensions/MultiplicationRank.lean) 用逐行核验的模 101 右逆证明取样雅可比行列式可逆。[MultiplicationOpen](../Extensions/MultiplicationOpen.lean) 将同一整数矩阵分别送到实数和有限域，推出实行列式非零及取样像有邻域。[Neighborhood](../Extensions/Neighborhood.lean) 通过范德蒙德矩阵的连续性和单射性得到 `coefficients34_interior`。`neighbourhood34` 在指定系数点附近给出真实可计算多项式的存在，显式次数条件为 \(\le32\)。本批没有把该局部结论外推成全局实稠密性。

### 独立重算原稿的三个余数

[复算脚本](recompute_chart34.py) 在全部 34 个整数权重上进行。按 `Random(33)` 的原规则抽取权重，取点与 [MultiplicationChart](../../MatrixFormal/MatrixCertificates/MultiplicationChart.lean) 和 [sample_check.py](../../MultiplicationBudget/sample_check.py) 逐项相同。固定零起始下标 29，活动列为 \(0,\ldots,28,30,\ldots,33\)。从因子首项下标顺序重建 `embed34` 的重排，35 个槽位逐个比对。

对每个权重施加整数偏移 \(0,\ldots,32\)，在每个节点 \(x=0,\ldots,32\) 计算原电路。输出对任一权重的次数至多 32。对偏移变量作拉格朗日插值，在 0 取导数，用公式
\[
 f'(0)=\sum_{k=1}^{32}(-1)^{k+1}\binom{32}k\frac{f(k)-f(0)}k .
\]
随后在节点变量上作牛顿插值，经下降阶乘基还原单项式系数，并逐项回代。对完整精确系数子矩阵 \(J\) 和取样子矩阵 \(A\) 使用 Bareiss 无分数消元。在整数上核验 \(\det A=\det V\det J\)，其中 \(V_{ij}=i^j\)。模 101 的结果如下。

| 量 | 余数 | 33 行整数矩阵的紧凑 JSON SHA-256 |
|---|---:|---|
| 系数子式 \(\det J\) | 53 | `e639f4396f02fbf65dce21db3ff4ea3ad747b6422cf03817e4deab3e39c1057f` |
| 取样子式 \(\det A\) | 66 | `717922c74064cc7af2f81bdaa6f73c619a05f7e6f09ed162826353b74e5b53e2` |
| 范德蒙德行列式 \(\det V\) | 87 | 由 \(\prod_{j>i}(j-i)\) 计算 |

[jacobian32.py](../../MultiplicationBudget/jacobian32.py) 的 1,122 个模系数条目、选列和行列式，与上面结果吻合。另对照 `sample_check.py` 的 1,089 个取样条目和 1,089 个逆矩阵条目。逐项核对原 Lean 表与迁移版的取样和逆矩阵数据，验证左右两种乘积次序均给单位阵。53、66、87 在本报告中是独立复算所得。本包 `jac_modular_unit` 断言模可逆，未将具体余数写进其命题。

## 三、开盒问题与生成器

[MultiplicationUniversalQuery](../Extensions/MultiplicationUniversalQuery.lean) 对任一乘法步骤都有两行相互独立的实参数。每行先用一个参数乘 1，再给 \(X\) 和之前的乘积依次分配权重。Lean 内部将最新寄存器放在首位，`row` 和 `rowCoeffs` 中的 `reverse` 恢复原顺序。`computes_iff_run` 的双向构造和补入零乘积的引理使固定长度编码覆盖所有更短程序。`run_coeff` 对真实多项式乘法逐项卷积，保留完整中间次数。

[BudgetQuery](../Extensions/BudgetQuery.lean) 令乘积预算为 \(m\)、目标次数为 \(r\)。`Exact` 限制 \(r\le2^m\)，要求第 \(r\) 项非零，并仅将最终读出的第 \(r+1\) 到 \(2^m\) 次系数设为零。`exact_iff` 还处理 \(r=0\) 时零多项式的特殊性。`box_iff` 用正半径下的上确界距离表达逐坐标的双向严格不等式。`freeBox_iff` 和 `rationalBox_iff` 说明存在同次数中心的正半径空盒、同次数输出不稠密、存在有理中心和有理正半径的空盒三者等价。缩小半径时同时控制末坐标到零的距离。`six_query` 与原六门查询相符。本批核对等价命题，未判定任何未决的空盒句。

[独立生成器检查](recompute_query.py) 对 [global_query.py](../../MultiplicationBudget/degree32/global_query.py) 的输出解析 S 表达式。按各寄存器的最高可能次数重建线性项，按左右因子所有指数对之和重建卷积，用符号单项式的重数逐条比较。检查量词、存在见证外的否定、最终各高次消零条件、盒中双向严格不等式及固定点有理常数。六门 32 次情形共有 62 个实权重、335 个逐层系数赋值、65 个最终系数槽位和 99 个末层条件。其自由盒查询的原始 ASCII 字节 SHA-256 为 `f8c1fac50a4a3721190e6e1ab970af63016645a4628aa7e4cdb3e80261f12a67`。

脚本核验了 \(m=0,\ldots,9\) 各自的最高次数情形，另验 \((m,r)=(0,0),(0,2),(6,0),(6,32),(6,65)\)，合计 15 个自由盒和另两个指定有理盒。五个内存负例改动了量词极性、卷积下标、末项消零、严格不等号及线性寄存器下标，均检出异常。这是对指定生成结果的外部符号核对。Lean 的一般结论关于权重、代数表达式与系数的数学语义，未直接形式化整个 Python 文本生成器。没有执行 SMT 求解。

## 四、来源与复核记录

`Extensions/check.py` 保存原始四文件的 `LEGACY` 字典，复用 `--core-build` 的路径不自动核对这些 Git blob。本次另从原稿逐项提取对象号，与字典一致，并核对迁移前后的定理、寄存器顺序及矩阵数据。四个原始对象如下。

| 原始 Lean 文件 | Git blob | SHA-256 |
|---|---|---|
| [MultiplicationMonomialRays](../../MatrixFormal/MatrixCertificates/MultiplicationMonomialRays.lean) | `667d6e44b518dd10f1e90b19e90324803605695f` | `7b44dce3247e91f60372110387192831f31f21abff7fd523dd13031b1ffaf888` |
| [MultiplicationOpen](../../MatrixFormal/MatrixCertificates/MultiplicationOpen.lean) | `07f654cd6b1602bf6612e7d1b1d14153963444e1` | `6693edf2045ce012f9999cdd7bb0d7d9a5cef2bdea202eb76ec6cc4830772d77` |
| [MultiplicationRank](../../MatrixFormal/MatrixCertificates/MultiplicationRank.lean) | `af21d3b779158bc4973f936a1643aa981a8c2e05` | `1cd5ab15916a87925f867885be869445a5bdf44100891141660f781578e84011` |
| [MultiplicationUniversalQuery](../../MatrixFormal/MatrixCertificates/MultiplicationUniversalQuery.lean) | `128e9f24485cefea509f79657a3c716b4976e117` | `891fa835c0e9a787afa08d6cc5ad777418b597cd79ab4647987d5efb22d4c013` |

| 输入或清单 | SHA-256 |
|---|---|
| `MultiplicationBudget/README.md` | `45026114ddab4828187bb4646d89a28c6956101a5de06c5f2361eab2114906cd` |
| `MultiplicationChart.lean` | `03c52b1cece1f6375fc6a5a22fc63d203df601e8393d07557fe7e39a77504667` |
| `jacobian32.py` | `bf372faf745a82349dec76d33b19d92177e7fbca75da6f93a895e1f60aba5f3d` |
| `sample_check.py` | `8e8b7d2314b45744603c178e764895503a28d200bc560f5f2620dc578193513f` |
| `global_query.py` | `f28563605c56492f852d745cae9d377d7f26375f503247639885593330546b96` |
| `recompute_chart34.py` | `b0a0e76210f2b7ad9ecea853c0cdc316713405b3d86f94b7addbb59af3000e58` |
| `recompute_query.py` | `81d28db639df1199b10597c941d20eff0ea0a95ff6813c6dd48388f1b276951d` |
| [检查程序](../Extensions/check.py) | `7c0b40e3f04788a924ebc4d3ee6b9d389ef651cb740ffecec6507b20cff6b5c3` |
| [审计清单](../Extensions/AUDIT.json) | `454b3518a89c0f0f2b0951424560bc15330975aaa3f21fbc83769853416991dd` |
| [声明表](../Extensions/DECLARATIONS.tsv) | `79d907cda4a11b4f5bf04215b49da4edaa6e6acd207019823a2a10197b293a46` |

在含指定提交且保留原始 Python 程序的检出中使用 Git 和 Python 3.12.14 标准库。三条命令均通过。另对 34 参数图改变嵌入权重次序、起点、取样条目或逆矩阵条目，四种内存负例均被拒绝。

```bash
python3 -IB Monograph/Audit/recompute_chart34.py
python3 -IB Monograph/Audit/recompute_chart34.py --compare-reference
python3 -IB Monograph/Audit/recompute_query.py
```

### 清洁重建

在 `1751021eb809241104698ed18dc1e690f37560d5` 归档 `Monograph/Histories`、`Monograph/EvenAnchor`、`Monograph/Extensions`、`Monograph/verify_package.py` 与 `Monograph/Legacy4371`。归档 SHA-256 为 `078b5171c05b51f60f6d1ae66a87071ebc43edb4d79e47558bb32a2ffe362c6b`。对照 Git 对象验证归档内文件。复用独立构建的公共核心，在 `/home/nuodeng/mf25-4371/blind-p1.CcQK1Jdl/core` 建立专用副本。按 `Legacy4371/verify.py` 的核心边界，根目录与 `MatrixCertificates` 下合计 128 个 Lean 源文件，另有四个配置和验证文件。`Connections` 属于独立包，本次没有导入。核心源码及配置的摘要为 `987529b58cb5ff4d43152c9d2b4f3c43e099f4c5927b617cccd55462bdc6961c`，384 个 `.olean`、`.olean.private`、`.olean.server` 分片的摘要为 `c2b195898b044ea8186e93cf9440c62109699d918a165c7dbd6856e7a0f3ca8a`。两项均以相对路径到文件 SHA-256 的映射按键排序，以无额外空白的 JSON 再作 SHA-256，重建前后相同。

使用 Lean 4.37.1 `6be762c4573d467cf3159beda61a8e74cc269a36` 和 mathlib `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`。`lake-manifest.json` 的 SHA-256 为 `73f3652fd83cfbc77796adecb06d33d43b0cde2ef36cb9beff2ea9d7515b59c4`。以下命令在归档根目录运行，`CORE` 指向上述副本，`d` 用于保存本次输出。只比较冻结清单，不写回。

```bash
export LEAN_NUM_THREADS=1 GIT_OPTIONAL_LOCKS=0
export MF25_REPLAY_LOCK="$HOME/mf25-4371/heavy-replay.lock"
mkdir -p "$(dirname "$MF25_REPLAY_LOCK")"
core="$CORE"
d=$(mktemp -d)
python3 -B Monograph/Extensions/check.py --core-build "$core" --report "$d/Extensions.rows.json"
```

在空白证明目录重新编译全部 8 个模块，使用 `--trust=0`、`-DwarningAsError=true`、`-DautoImplicit=false`、`-DrelaxedAutoImplicit=false`，无警告。逐个调用 `leanchecker -v` 按导入重放，重放清单覆盖全部 8 个模块。`#print axioms` 与程序收集的依赖逐名吻合。审计覆盖 460 条本地声明，含 343 个 theorem 条目及编译器生成项。其中 336 条使用三项标准公理，114 条只用 `propext`，3 条只用 `propext` 与 `Classical.choice`，另 7 条无公理依赖。 公理并集为 `propext`、`Classical.choice`、`Quot.sound`。未发现 `sorry`、`admit`、`native_decide` 或自定义公理。

`AUDIT.json` 和 `DECLARATIONS.tsv` 均与冻结版逐字节一致。另从单独保存的逐项依赖记录重查模块归属、声明唯一性、源码位置和直接依赖，独立重建的 114 条具名证明表再次吻合。`Extensions.rows.json` 的 SHA-256 为 `4670ae65a4b1ff69adfe35dac2e5bdead9658ac5db99710c5a0692fb9fe4123d`。
