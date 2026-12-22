# 三次菜单的瓶颈路径、私有谱与表示最小值

本补充在 `cubic2-lean.tar` 的冻结版之后新增。导入 `StructureCompetition.CubicMenus.Bottleneck` 即可使用下列定理，统一位于 `StructureCompetition.CubicMenus` 命名空间。冻结版的原有出口与审查入口没有随本补充改动。

## 1. 从端点和相邻边得到递增路径

设 $n\ge1$、$1\le t<\infty$、$b\ge0$。每条边的成本取其通过测试的正误差的最大值，没有成功的正误差时取零。两个端点分别反映可保留的正谱和负谱个数。

| 文件 | 关键声明 | 核实内容 |
|---|---|---|
| `BottleneckEdges.lean` | `endValue_isGreatest`、`gapValue_isGreatest` | 每个端点和每条严格有序边分别有取到的最大值。`endValue_eq_zero_iff`、`gapValue_eq_zero_iff` 处理空的正成功集合。`endValue_full`、`gapValue_one_step` 给出两个零成本边界。 |
| 同上 | `menuValue_bottleneck` | 对每个非空菜单，最大成本由反射后的最小切口、最大切口或某对相邻切口给出。 |
| `BottleneckOptima.lean` | `endValue_tight`、`gapValue_tight` | 任意正的单项最优值都用尽质量预算。 |
| 同上 | `endValue_optimum`、`gapValue_optimum` | 端点只需单一符号，给出正、负两种球面见证。任一正成本边有同一球面见证令两端距离同时等于边成本，其余位于该边之外的切口距离均不小于它。 |
| `Bottleneck.lean` | `CutPath.adjacent_iff`、`CutPath.path_maximum` | 路径是长度为正的严格递增计数序列。相邻位置恰对应所选菜单中的相邻计数。路径成本包含两端及每一条连续边，单节点路径仍计算两端。 |
| 同上 | `pathBottlenecks_eq_menuCosts`、`pathBottlenecks_finite`、`cubic_path_minimum` | 至多 $j$ 个节点的路径瓶颈值集合恰等于原有 `menuCosts`，是有限集。对 $a>0$、$b=2a^3$、$j\ge1$ 和单位球面与闭球之间的任意紧测试集，其最小值可达，等于原矩阵游戏两种误差及所有表示下相应的最小值。 |

独立取最大值的关键是隔离一个测试。用初段 $\{0,\ldots,p\}$ 保留右端点，或从全部计数中删去 $(p,q)$ 内的整数以保留这一条边。其余相邻间距只有一，无法容纳 $u,v\ge1$。于是原有的菜单最大值定理可直接给出每一项的最大值。正最优值的质量等式再由严格违反判据推出。这里没有调用二分或贪心算法。

## 2. 私有谱的精确范围

`BottleneckPrivate.lean` 用于核对 `MATRIX-POLYNOMIAL.md` 第 4 节。给定切口 $p$，取 $p$ 个 $+u$ 与 $n-p$ 个 $-u$，$u=n^{-1/t}$。在 $a>0$、$0<b=2a^3<u$ 时，严格越带使负坐标只能选左字母，正坐标只能选右字母。`flat_component_iff` 恢复整个分量词。`private_sphere_unique` 给出单位范数、唯一原分量及其指定闭像。`private_sphere_excludes_nonmaximal` 显式排除了全部非极大闭像。

`flat_sphere_all_cuts` 及 `private_sphere_unique_iff` 确认严格边界。$b\ge u$ 时该平坦谱在每个切口中，等号也包括在内。这个反向断言针对上述指定谱点，不断言大带宽下每个切口都没有其他私有点。

## 3. 表示比较和扩展误差

`BottleneckPresentations.lean` 采用非空、大小至多 $j$ 的菜单。上层无可用菜单时，扩展非负实数的下确界为 $\infty$。`compact_presentation_comparison` 只要求原模型稳健分量有限非空且稳定核与稳健开集相同。它对任意拓扑空间上的连续满射给出比较，不额外要求开性、适当性或截面。`compact_presentation_minimum` 将两种规则同时落实到恒等表示上。定义值域集合时，新域与输入同宇宙，逐表示比较本身允许不同宇宙。

- `matrix_presentation_minimum` 和 `block_presentation_minimum` 适用于任意非空紧测试集，`block_sphere_nonempty` 用每块的端点见证给出最大度量球面的非空性。
- `matrix_presentation_curves` 和 `block_presentation_curves` 对每个 $R>0$、$\delta\ge0$、$j\ge1$ 明确给出两种表示最小值的球、球面阈值。分块各自可用不同阶数和多项式，底域统一。单块一字母的球面阈值为一，分块一或二字母的内部词数为零。
- `cubic_zero_extended_minimum` 给出参数零时所有表示中的两个最小值均为零。`cubic_extended_advantage` 对正参数给出一项最小误差严格为正当且仅当 $2N>n$。

## 4. 验证范围

使用 WSL Ubuntu、Lean 4.37.1、`LEAN_NUM_THREADS=2`。在冻结包的单独副本中复用此前独立重建得到的依赖产物，增量构建 `lake build StructureCompetition.CubicMenus.Bottleneck`。逐字节比对五份源文件和专用树中的交付副本，随后对五个新增模块逐源运行 `lean --trust=0` 并逐一调用 `leanchecker`，均成功。检查基于现有依赖环境。

通过新入口逐项执行 `#print axioms`，覆盖 33 条 theorem、14 条 lemma、15 个定义和一个结构。另对五个模块的 124 个不同本地声明名分别运行 `Lean.collectAxioms`，用 `ConstantInfo.getUsedConstantsAsSet` 跟踪类型和证明的依赖交叉核对，覆盖 39,899 个可达常量。两套结果一致，无未解析引用。100 项依赖 `propext`、`Classical.choice` 和 `Quot.sound`，5 项仅依赖 `propext`，1 项依赖 `propext` 和 `Quot.sound`，18 项不用公理。
