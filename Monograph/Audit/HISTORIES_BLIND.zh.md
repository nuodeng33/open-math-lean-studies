# 第一章独立复核 · 保留因子次数的 32 次输出分类

**独立复核通过。** 被审版本为 `1751021eb809241104698ed18dc1e690f37560d5` 的 `Monograph/Histories`，目录树 `8b265773159eff134aa8514991a3d12003c39c0f`。先独立阅读研究快照 `084c682fdabdd61b3dacb44b6bfecb195a22f322` 的 [32 次分类稿](../../MultiplicationBudget/degree32/classification.md) 与 [枚举脚本](../../MultiplicationBudget/degree32/classify.py)，从可用次数的定义重算，再对照被审命题、证明和表格。两份研究输入在被审提交中均未改变。

**复核中发现一处上界加强。** 原稿重复四次乘积一项给出 29 个参数。形式化证明只需 28 个参数。下面逐步列出少用一个参数的理由。三条主路径、其余十七条严格路径的逐行上界和另外四种重复高度均与原稿相符。

## 一、对象和量词

[Run](../Histories/Run.lean) 和 [Programs](../Histories/Programs.lean) 从 \(1,X\) 的实线性张成空间出发。每门的两个实际因子都必须属于当前空间，随后加入它们的乘积，最后可任取线性组合。`history` 只在单门内把两个自然次数排成非降序，保留门的先后次序。`program_iff`、`tagged_iff` 与 `programImage_eq` 把有序实因子列表、带标签的计算和核心 `Computes` 模型双向对应。允许零因子、常数乘法和冗余步骤。`Tagged` 还要求输出的实际次数恰为 32。

[Cover](../Histories/Cover.lean) 的 `Covered k` 要求由有限多个从 \(\mathbb R^k\) 到 \(\mathbb R^{33}\) 的多项式映射覆盖。参数可补零，允许空集合和多个分支。对多于 \(k\) 个多项式观测量，`Covered.dependence` 把各分支的非零关系相乘。取 33 个坐标，利用连续性延伸到并集的闭包，`Covered.no_interior` 在 \(k<33\) 时排除非空内点。该论证控制的是实数域上所有输入及其闭包，抽样雅可比秩在此没有用来证明上界。

## 二、严格增长部分

从 \((0,1)\) 出发，在每一步枚举当前所有正次数的无序对，只有和大于当前最大次数时才加入该和。独立脚本在六步结束时检查目标 32。Lean [Schedule](../Histories/Schedule.lean) 使用的提前剪枝由 `Strict.range` 保证，`schedules_iff` 同时给出充分性与必要性。对每一步的参数代价，独立脚本按原稿列出所有低次交叉项的可能次数，在其最大值以内删去旧主元。将剩余整数位置个数与直接因子参数数目 \(i+j-2\) 取小。终端另计八个读出参数。严格增长的 20 条历史按所得上界分组如下。

| 参数上界 | 28 | 30 | 31 | 32 | 33 |
|---|---:|---:|---:|---:|---:|
| 历史数 | 2 | 4 | 3 | 8 | 3 |

[Degrees](../Histories/Degrees.lean) 中 `factor_at_degree` 先从因子次数为正得到首项标量非零，再从各主元互异恢复唯一的下标。`normalized_step` 通过空间包含保留后续原计算。[Updates](../Histories/Updates.lean) 和 [Strict](../Histories/Strict.lean) 给出了每种参数计数对应的多项式参数化。若第一因子次数是 1，该因子没有可调的低次非常数项，`short_update` 使用相应高度。原稿的两个附加限制均有单独证明。

- 在次数列 \(0,1,2,4,6\) 后执行 \(6\times6\)，变化中高于八次的部分只需一个参数，余下缺口为 \(3,5,7,8\)。`special_update` 共计五个参数。
- 先倍增至八次可用 \(G=X^4+cX^3\)、\(H=G^2+uX^6+vX^5+wX^3\) 表示。[Prefix](../Histories/Prefix.lean) 从真实空间推出该包含。[Depth](../Histories/Depth.lean) 为每个可访问因子传播普通符号次数上界。当该次数至多 4 时，调用高次项引理，用九个实参数覆盖第 23 至 32 次的十个系数，再给其余低次系数 23 个自由参数。

独立枚举的 20 行与 [Catalogue](../Histories/Catalogue.lean) 的每个因子对及参数上界逐项相同。三条 33 参数历史的前四步均为 \((1,1),(2,2),(4,4),(4,8)\)，后两门分别为 \((4,12),(16,16)\)，\((8,12),(12,20)\) 和 \((12,12),(8,24)\)。`table_size` 保证未重计，`strict_parameters` 为真实程序提供逐行的覆盖。`exact_main_bound` 对三条主路径同时给出 33 参数足够和更少参数不够。其余行使用上界，未断言每个上界均可达到。

## 三、迟延、重复与消去

[Cut](../Histories/Cut.lean) 中 `Walk.inspect` 保持当前真实空间中存在达到最大次数的元素，找出首个不增长步骤或超出目标的末门。前五步的最高次数至多为 32。若第六步产生更高次数，输出恰为 32 迫使该乘积的读出权重为零。冗余门可直接去掉。五步达到 32 必须步步倍增。[Delay](../Histories/Delay.lean) 的 `prefix_forced` 还证明，若出现一个不增长步骤，其余五步的前、后段均为倍增。常数因子只能产生旧空间内的乘积。

在 \(j\) 次倍增之后，满足 \(0<a\le b,\ a+b\le 2^j\) 的真实因子次数必为二的幂。枚举 \(1\le j\le5\) 共 35 种正次数迟延情形，其中 15 种是等次重复，另 20 种是不等次乘法。前移后，20 种不等次乘法落到十条不同的严格增长历史，全部在淘汰行中。[Swap](../Histories/Swap.lean) 的 `exchange` 证明两个低次因子均不需要刚产生的较高次寄存器，交换后得到同一终态空间。[Reorder](../Histories/Reorder.lean) 和 [Main](../Histories/Main.lean) 的 `exhaustion` 保留输出及所需新历史的真实见证。

| 重复乘积次数 | 2 | 4 | 8 | 16 | 32 |
|---|---:|---:|---:|---:|---:|
| 原稿和原程序上界 | 25 | 29 | 31 | 32 | 32 |
| Lean 与独立复算上界 | 25 | 28 | 31 | 32 | 32 |

重复四次时将低次空间扩充到全部次数不超过 4 的多项式，随后三个倍增门的参数代价是 3、7、10。对第二个倍增门 \(8\times8\)，变化次数至多 \(8+4=12\)。删除主元 \(0,1,2,3,4,8\) 后仅余 \(5,6,7,9,10,11,12\)，故只需七个参数。加上八个读出参数即为 28。[Witness](../Histories/Witness.lean) 的 `costs_four` 和 `duplicate_prices` 分别检查这条加法和汇总表。这个较强的覆盖立即蕴含原稿给出的 29 参数覆盖。

[Repeated](../Histories/Repeated.lean) 对重复八次调用 `DualEight.cover`，在三个候选主元的有限分支中允许约化差为零，后续两门用一般延拓界。重复 16 次、32 次时先对乘积块证明符号次数上界，再用高次项覆盖。证明均未假定消去后仍有某个指定次数。`duplicate_bound` 和 `duplicate_table` 对每个重复高度允许延迟到之后任何合法位置。

## 四、三个主像与全部淘汰像

[Register](../Histories/Register.lean) 和 [Wires](../Histories/Wires.lean) 给出每个图全部 35 个实权重上的带标签计算，`labelled_interior` 将核心的确切次数开像见证转给原标签。[Normalize](../Histories/Normalize.lean) 和 [Match](../Histories/Match.lean) 逐步归一化实际因子，按原导线顺序重组权重。`image_eq_wire` 对每一主标签分别给出与对应导线像在最高系数非零处的集合等式。

[Exclusion](../Histories/Exclusion.lean) 与 [Main](../Histories/Main.lean) 给出共同的非零多项式关系，作用于所有不属于三条主标签且长度至多六的合法程序。`program_classification` 分别刻画原像有内点和闭包有内点两件事。`labelled_output_decomposition` 给出集合并。不同标签可能产生相同输出。`catalogue_witness`、`duplicate_witness` 及 `alternate_example` 具体说明 \(X^{32}\) 可由不同标签产生，甚至相同主元次数列也会对应不同的内点结论。这里没有断言三张主图的并在全空间稠密。

## 五、复核记录

| 输入或清单 | SHA-256 |
|---|---|
| `classification.md` | `04ae55fa06e8282ea41bad359e6d5d19c25dffc5f5b427806c0dbc58fdb109be` |
| `classify.py` | `871e3cd4698e562333f2fd056369e21518185a353b1ea1b51fe3f05dbe696fe4` |
| [独立枚举脚本](recompute_histories.py) | `00dbcc914a11582634ddd076838b99cfb27b40cdac97031d5f852d40554bff1f` |
| 20 行标签及参数界的紧凑 JSON | `33a22e19b18502b5e6dc2f423626480c97aaa2a8444fc099bf5b4bc1fe85db8e` |
| [检查程序](../Histories/check.py) | `28ab4cf949cf5c2b840459594053c052433de1b817ce6e63703dfdd80907e732` |
| [审计清单](../Histories/AUDIT.json) | `4171de1b5c4a0d7021a6949720609f6bd3dd53c5b4530e6c581c78ee345a308c` |
| [声明表](../Histories/DECLARATIONS.tsv) | `0e9de54d72e0545287c448c8ae749dab918cd8b029e96ad28e38c40d84f3ee0c` |

在含两个指定 Git 对象的检出中运行下列两种方式，均通过。第一项只需 Git 和 Python 3.10 以上的标准库。第二项调用原稿枚举程序逐行核对，本次使用 Python 3.12.14 与 NumPy 2.3.5。内存负例分别改动严格表的一对因子、一个参数界、一个主标签、重复四次的加强界，均检出不符。

```bash
python3 -IB Monograph/Audit/recompute_histories.py
python3 -IB Monograph/Audit/recompute_histories.py --compare-reference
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
python3 -B Monograph/Histories/check.py --core-build "$core" --replay-lock "$MF25_REPLAY_LOCK" --build-dir "$d/Histories-build" --report "$d/Histories.rows.json"
```

在空白证明目录重新编译全部 23 个模块，使用 `--trust=0`、`-DwarningAsError=true`、`-DautoImplicit=false`、`-DrelaxedAutoImplicit=false`，无警告。逐个调用 `leanchecker -v` 按导入重放，重放清单覆盖全部 23 个模块。`#print axioms` 与程序收集的依赖逐名吻合。审计覆盖 447 条本地声明，含 314 个 theorem 条目及编译器生成项。101 项无公理，20 项只用 `propext`，6 项用 `propext` 和 `Quot.sound`，4 项用 `propext` 和 `Classical.choice`，316 项使用全部标准三项。 公理并集为 `propext`、`Classical.choice`、`Quot.sound`。未发现 `sorry`、`admit`、`native_decide` 或自定义公理。

`AUDIT.json` 和 `DECLARATIONS.tsv` 均与冻结版逐字节一致。另从单独保存的逐项依赖记录重查模块归属、声明唯一性、源码位置和直接依赖，独立重建的 145 条具名证明表再次吻合。`Histories.rows.json` 的 SHA-256 为 `4e52282e17b473710d87a4b2077237493bcc6028165296c17c0607cff3f7a012`。
