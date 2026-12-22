# 第八章矩阵多项式补充结果的第四关盲审

**审查范围**　本轮验收任意首项符号的矩阵多项式、微分与局部开性、达到次数界时的区间几何和稳定性、混合符号的有序块，以及真实分量菜单的切点分布。原始补充包为 `chapter8e-lean.tar`，最后的构建和导入重放依据修订包 `chapter8f-lean.tar`。两包新增的 20 份数学源码逐字节相同。上游两个临界证明及检查入口的修订情况另见 `TRANSITION_CRITICAL_BLIND.zh.md`。

## 来源和独立性

先从 `084c682fdabdd61b3dacb44b6bfecb195a22f322` 的 `StructureCompetition/MATRIX-POLYNOMIAL.md` 全文、`CUBIC-MENUS.md` 和 `CUBIC-TRANSITION.md` 两节提取验收目标，区分谱的排序、极值方向、导数与开性的强弱、两种误差和两种计数，再核对受审源码。我没有参与这批证明的编写，未以历史审计文本判断其正确性。第六节引述的文献优先权不在本轮核对范围。

| 冻结包 | SHA-256 |
|---|---|
| `chapter8d2-lean.tar` | `961a206c6b80c95919f285d658c9a203d4ba34ae50180ed91a41b97cde48fba5` |
| `chapter8e-lean.tar` | `2201ab3544fd44c2191026f031043ce6bcdce51fa4a394ae8e09e9d27f44ea38` |
| `chapter8f-lean.tar` | `8dbc05cb1e2a5c4597ee69a50defdfd18efdea00fdb881739a09dfe8a672b88a` |

直接范围为 `MatrixPolynomial/` 中 8 份 `LeadingSign*`、5 份 `SharpRanges*`、3 份 `Differential*` 及 `BlockAnalytic`、`BlockSigns`，另有 `CubicTransition/Assignments`、`ComponentLabels`，两个根导出和两个公理入口。下文分别省略 `StructureCompetition.MatrixPolynomial` 和 `StructureCompetition.CubicTransition`。复查这些文件时也重建并重放了它们的本地依赖。先前已存在的整个矩阵章节没有重新计算为这 20 份的新增成果。

## 原多项式的首项符号与实际字母

原稿导言和第 1、2、5 节对应 `LeadingSign*`。

- `OddRealPoly` 只要求实多项式的自然次数为奇数，因而排除零多项式和常数。`positive` 按需取负，次数保持，`evaluate_val` 在原始输入矩阵上给出调用者所给 $p(A)$ 的逐矩阵等式。`proper_evaluate`、`surjective_evaluate`、`continuous_evaluate` 分别给出真映射、满射和连续性。
- `turns` 使用穿孔邻域内的严格不等式。`cut_iff` 只切严格极值，驻点拐点仍在原分支中。`loci` 保留原多项式的判据，稳健、稳定和点开三个集合相等。测试要求没有谱值为严格极值点，以及任意两个不同谱值的多项式像不同。谱值本身可以重复。
- 取负时，若 $Y$ 的谱按升序排列，则 $\lambda_i(-Y)=-\lambda_{n+1-i}(Y)$，此处下标从 1 起。`reflect_sorted` 通过特征多项式对重数有效地证明这一点。`position` 反转的是输出排列的位置，输入区间仍按原顺序编号。`component_input` 保持分量的原始矩阵集合，`word_spec` 将每个输出位置追溯到原输入分支。`word_bijective` 的目标用开值域内严格递增参考列定义。`closed_output` 才使用各个原值域的闭包及弱递增谱。这样也覆盖碰到闭区间端点及边界处谱值相等的情况。
- `branch_band_iff` 以原始闭值域中的点距目标至多 $\delta$ 表达区间膨胀。`coverCount_image` 对任意测试集同时变换输出与测试集。闭球和全空间对反射不变，分别有 `coverCount_ball` 和 `coverCount_global`。没有把一般不对称测试集当成反射不变。
- `exact_count` 对原始连通分量的闭输出给出可达到且不可再小的全局覆盖数 $\binom{n+\tau-1}{n}$。`count_le_degree` 用 $\binom{n+(D-1)/2}{n}$ 作上界。最少覆盖数与所有极大闭输出的数量是不同问题。`any_global_cover` 还对任意保留输入的连续满射给出字面闭覆盖的下界，分量空间可无限。

## 误差、表示和块结构

`native_policy` 对原始映射给出两种误差相同。`compact_minimality` 在非空紧测试集和正预算下比较任意连续满射，比较每种表示策略时需要对应的分量空间非空。全空间采用扩展非负实数，`global_minimality`、`global_minima` 包含无可选菜单的情形，恒等表示达到两种最小值。半代数表示若满足保留输入的连续满射条件，当然也在比较范围内。这里没有对任意外来表示赋予相同的分量结构。

对 $R>0,\delta\ge0,j\ge1$，记 $\tau$ 为经膨胀后覆盖 $[-R,R]$ 的最少标量分支数。

| 测试集 | $W_R\le\delta$ 所需的最少预算 |
|---|---|
| 算子范数闭球 | $\binom{n+\tau-1}{n}$ |
| 算子范数球面，$n\ge1,\tau=1$ | 1 |
| 算子范数球面，$n\ge1,\tau\ge2$ | $\binom{n+\tau-1}{n}-\binom{n+\tau-3}{n}$ |

`ball_curve`、`sphere_curve` 按闭误差阈值接受等号。`global_curve` 用全线膨胀覆盖数。`global_infinite` 则用未膨胀的全线覆盖数，正预算时全局误差无穷恰当 $\tau_0(\mathbb R)>1$ 且 $j\le n$。`large_ball_all_norms` 的量词先选择公共半径下界，再量化更大的算子范数测试球及任意实误差范数。对于原映射，自适应误差为零，小于全局覆盖数的正预算有正误差，达到覆盖数后为零。该结论没有给出任意实范数下的同一数值误差曲线。

`block_analytic`、`block_derivative` 和 `block_regular_iff` 处理有限个正首项多项式组成的有序块，导数按块作用，整体可逆恰当每个块可逆。`signed_block_analytic`、`signed_block_loci`、`signed_block_curves` 允许每块独立选择首项符号，通过逐块输出等距变换处理。球面公式要求块指标有限且非空，各阶数 $n_i\ge1$，块间取最大算子范数。设 $k_i=\binom{n_i+\tau_i-1}{n_i}$，$\tau_i\le2$ 时 $b_i=0$，其余情形 $b_i=\binom{n_i+\tau_i-3}{n_i}$。球和球面的预算分别是 $\prod_i k_i$ 和 $\prod_i k_i-\prod_i b_i$。单字母块本身可贡献端点，故出现这种块时减项确为零。

## 微分与局部开性

原稿第 1 节及第 6 节的比较在 `DifferentialFrame`、`DifferentialFormula` 和 `DifferentialCriterion` 中以实 Fréchet 导数落实。固定输入的一个酉或正交对角化 $U^*AU=\operatorname{diag}(d)$。对任意 Hermitian 方向 $B$，有
$$
 (U^*D p(A)[B]U)_{ij}=s_p(d_i,d_j)(U^*BU)_{ij},\qquad
 s_p(x,y)=\begin{cases}
   p'(x),&x=y,\\
   (p(x)-p(y))/(x-y),&x\ne y.
 \end{cases}
$$
`raw_differential` 的多项式归纳在乘 $X$ 一步使用 $p(A)B+D p(A)[B]A$，保留乘法次序。`real_differential` 通过实线性嵌入及有限维连续左逆回到自伴子空间，未把 Hermitian 矩阵当成复向量空间或乘法封闭的代数。

`regular_iff_slopes` 的必要性用特征基下全为 1 的 Hermitian 目标测试满射性，充分性则逐项消去非零斜率再用有限维。`regular_iff` 把这归为所有谱点上的一阶导数非零及不同谱值的像不碰撞。`regular_implies_open` 给出单向蕴含。`simple_open_iff_regular` 只在谱点处的一阶导数为零时要求二阶导数非零。`cube_open_singular` 对每个正维数给出矩阵立方在零点通过三种拓扑判据但导数奇异的实例。

## 达到次数界时的区间几何

原稿第 3 节对应 `SharpRanges*`。

1. 若正首项多项式的 $\tau=(D+1)/2$，其严格极值点数达到 $D-1$。每个上升分支都无法从上升分支覆盖中删去。`rise_private_exists` 因此为每个上升分支选取只属于它的见证。`RisePrivate.after_max` 与 `before_min` 从左右递推，排除见证落入其他下降分支。`sharp_private_points` 同时给出严格递增次序与对所有闭值域的唯一归属。
2. `sharp_descent_eq` 将每个下降闭值域精确识别为相邻两个上升闭值域的交集，`sharp_descents_ordered` 对先后出现的任意两个下降区间给出严格分离。证明对两端的无界分支分别处理。
3. `sharpPoly_integral` 对任意实上限和任意实参数给出原稿积分恒等式，包括 $r=1$ 的空积。`sharpPoly_extrema_order`、`sharpPoly_pair_turns` 在 $0<\varepsilon<1/4$ 定位成对的严格极大、极小点。`sharpPoly_geometry` 和 `sharpPoly_private_neighborhood` 则要求充分小的正参数。固定这样一个参数后，先选共同有序见证、系数开邻域、共同半径和正容差，再对邻域中每个多项式证明次数、导数实根单性与数目、最小覆盖数和下降值域分离。`PrivateIntervals` 包括闭半径和开半径两条归属结论。配合已有球体误差曲线，见证半径以上的测试球对较小菜单有共同正下界。允许变动的是固定维度的系数，无任意表示变形的稳定性断言。

**精确边界反例**　取 $r=3$、$\varepsilon=6/25<1/4$。直接积分得到
$$
 p(x)=x^5/5-3x^4/2+(13-2\varepsilon^2)x^3/3+
       (3\varepsilon^2-6)x^2+(4-5\varepsilon^2+\varepsilon^4)x.
$$
第二个局部极小值与第一个局部极大值之差为
$$
 p(2+\varepsilon)-p(1-\varepsilon)
 =\frac{127566208}{146484375}-\frac{261767959}{292968750}
 =-\frac{6635543}{292968750}<0.
$$
首尾上升分支已经覆盖全线，两个下降分支的值域发生重叠。没有单支覆盖全线，所以 $\tau=2<3$。这说明确定折点位置的参数界不足以保证锐覆盖。当前证明把这两个结论的参数范围分开，保留了原稿所需的限定。

## 真实分量及其切点分布

`CubicTransition/Assignments`、`ComponentLabels` 将 `CUBIC-MENUS.md` 第 3–10 行和 `CUBIC-TRANSITION.md` 第 43–50、154–159 行中的菜单量词接到保留输入的表示。

- 对 $a>0,t\ge1$ 及任意连续满射 $q$，`component_labels` 为复合映射的稳健分量、稳定分量分别提供标签函数。每个分量的全部输出必须非空且包含于同一切点的允许集合，标签与测试目标无关。无需假设 $q$ 开、分量有限、标签唯一或标签互异。
- `Labelled.menu_le` 证明把所选分量替换为对应切点集合不能增大最坏误差。若分量菜单的缩放误差趋于理论最优水平，去重切点菜单的误差夹在理论最优与原误差之间，因而具有同一极限。`component_limit` 随即调用切点定理。
- 设选择 $N$ 个分量，合并后有 $M$ 个不同标签，$1\le M\le N\le k$。`assigned_error` 给出两个经验分布函数之差在全实轴上至多 $1-M/N$。当 $M/k\to1$，同时有 $N/k\to1$，按分量计重与按不同标签计数得到同一极限。`fixed_component_limit` 的抽象结论允许 $\zeta=0$，直接给实际三次分量分配标签仍须 $a>0$。`critical_component_limit` 使用 $\alpha<1/t$ 对应的正归一化水平。这里要求分量菜单达到相同的渐近最优水平，未断言所有任意表示都必有这样的菜单。

## 独立有限检验

除逐项阅读证明外，我另行作了以下精确算术对照。

- 将次数至多五、各系数取 $-1,0,1$ 的所有多项式，在节点 $-2$ 至 2 的所有有序对上，按矩阵幂的一阶变分与两点差商分别计算，18225 项一致，含重节点。
- 对 $r=1,\ldots,20$ 和 $\varepsilon=1/1000,1/32,1/8,6/25$ 用有理数卷积及积分核对 1520 个极值点。80 个样例中 60 个具有严格分离的下降区间，另 20 个没有全部分离。上面的反例再用展开式复算一次。
- 对 $n=1,\ldots,5$ 和字母数 1 至 6 共枚举 917 个多重集，并对阶数各为 1 至 3、字母数各为 1 至 4 的 144 组双块核对端点事件的计数。
- 对五种标签、1 至 10 个分量的 3002 个标签多重集，在六个阈值上检查计重分布与去重分布的差界，18012 次均满足。有限检验仅用于交叉核对，连续参数和渐近量词依据上述一般定理。

## 独立构建、公理和重放

本轮另建空 WSL 项目，开始时没有本地 `.olean`。只链接锁定的外部依赖缓存。Lean 为 4.37.1，提交 `6be762c4573d467cf3159beda61a8e74cc269a36`，mathlib 为 `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`。依赖锁的 SHA-256 为 `73f3652fd83cfbc77796adecb06d33d43b0cde2ef36cb9beff2ea9d7515b59c4`。核对依赖清单中每个包的实际提交和跟踪文件状态，在 `lake env` 给出的路径下逐文件执行 `lean --trust=0 -DautoImplicit=false -DrelaxedAutoImplicit=false -o "$obj" "$src"`。各包的项目产物相互独立。

修订包以 `Audit.AxiomsCubicTransition`、`Audit.AxiomsExtensions` 为根。按正斜杠相对路径排序，每份 Lean 源码取原字节的小写 SHA-256，加两个空格、相对路径、LF，连接清单后再取 SHA-256。两份盲审复用这一次联合复验的完整依赖结果，直接目标中的两个相变入口也有重合，不能相加当作不重复模块。

| `8f` 范围 | 模块数 | 声明记录 | 定理常量 | 具名证明 | 来源清单 SHA-256 |
|---|---:|---:|---:|---:|---|
| 临界与最小值九份及两入口 | 11 | 85 | 80 | 54 | `eced986202fdbd19a782083cc52bff315c17d72fc91e429331c4b8a0d871679f` |
| 新增二十份及四入口 | 24 | 358 | 281 | 128 | `caa099945775f14c9a261e9d8cc248e7cd28358122f7cb6d65796eaa7d8be334` |
| 合并的直接目标 | 33 | 443 | 361 | 182 | `af2eb38776409babee5a5dca96766fb38882a6e21cd33bea385aef69b391c0fb` |
| 完整依赖闭包 | 173 | 3900 | 3288 | 1639 | `3b51ba44347bc0ce4a361b1c9be2ee39391f03980fbca0b02a285a681357b297` |

两个公理入口按源码重生成后逐字节相符，公开打印项分别为 242、283。另以 `module` 加逐模块 `import all` 遍历完整本地环境，包括私有及自动生成声明。逐项核对 `collectAxioms` 和 `#print axioms` 结果，只使用 `propext`、`Classical.choice`、`Quot.sound` 的子集。3900 条按模块和名称记账，3892 个不同名称。六组自动等式出现两次，一组出现三次，对每个重复名称逐项核过类型和证明体相同。具名证明另按源文件位置比对。

我另在 Windows 上从冻结包逐文件读取源字节，重新解析本地导入，再按同一规则计算清单。入口、依赖闭包和清单摘要与 WSL 的独立解包目录相同。

### 导入重放

本次直接调用 Lean 4.37.1 随附的 `LeanChecker.olean` 中 `replayFromImports`。这是 `leanchecker` 默认模式针对每个选中模块执行的重放函数。命令行按前缀选择时，名称与子目录重合的模块会带入所有子模块。为控制内存，我按依赖次序显式给出每个完整模块名，在独立临时检查程序内逐个调用，单线程，每进程最多 8 个。没有把核验代码加入受审源码。以下为一个模块的示例。

~~~bash
LEAN_NUM_THREADS=1 lake env lean --trust=0 --stdin <<'LEAN'
import LeanChecker
open Lean
#eval do
  initSearchPath (← findSysroot)
  replayFromImports `StructureCompetition.Spacing.Core
  IO.println "verified-from-imports StructureCompetition.Spacing.Core"
LEAN
~~~

检查程序仅在该函数返回后记录对应名称。逐批核对退出码、诊断、调用清单和成功记录的顺序与数量。重放使用 Lean 内核在各自的导入环境中重查新声明，含私有部分。构建与重放使用同一内核，独立性来自重新提取输入、独立构建和分开的数学核对。未从空内核重建外部依赖。

修订包的 173 个模块分 22 批，均无警告、错误、遗漏或重复。重放前后 519 份本地对象分件的 SHA-256 均保持不变。重放子进程峰值为 2,652,984 KiB。`CriticalScale` 和 `CriticalLaw` 分别在第 163 和 169 个位置成功返回。

### 补充部分的独立复核

- 20 个新增文件中，18 份矩阵多项式源码有 342 条声明记录、269 条定理常量、119 条具名证明。两份分量标签与分布源码有 16 条声明记录、12 条定理常量、9 条具名证明。`8e` 与 `8f` 的这 20 份源码逐字节比较一致。`8e` 作为差异核对输入，完整的无遗漏重放针对 `8f`。
- 我另写了 18 项只依赖公开导入的外部重述，核对负首项处理、词与闭像、球和球面、混合符号块、导数、立方退化、积分锐例与稳定性。还对逐尺寸给出的连续满射，分别取稳健分量与稳定分量作为菜单的真实指标，将 `component_labels` 的存在性接到 `fixed_component_limit`，同时检验去重和计重的收敛陈述。两项组合测试采用每项均为正的立方参数，主定理允许一般最终有效的标签族。全部经 `--trust=0 -DwarningAsError=true` 检查，无诊断。

**验收意见**　修订包中上述 20 份新增模块及其依赖通过数学语义审查、独立构建、公理核对和逐项导入重放。折点定位与锐覆盖的参数界、原映射与任意表示的量词、算子范数曲线与任意实误差范数的结论须维持本报告所述区分。
