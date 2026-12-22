# 第八章网格、三次菜单算法与相变函数的独立复核

网格引理的主结论、有限菜单优化、精确算术求解和下列相变函数定理可单独验收。网格原稿末句需要单向解释。给定冻结包的相变结果保留了两条边成本极限假设，尚未形成从有限矩阵问题到全部渐近式的无条件证明。

## 来源及范围

我没有参与这批 Lean 证明。先从 `084c682fdabdd61b3dacb44b6bfecb195a22f322`（R）读取 `StructureCompetition/SPACING.md`、`CUBIC-MENUS.md`、`CUBIC-TRANSITION.md`，独立列出目标、反例和边界，再解包检查冻结版。没有把历史审计报告作为证据。此前为另一章查阅过项目语法示例，包括旧版 `Confinement.lean` 的开头。这一情况不涉及本批证明的编写或既往审查结论。

待验输入为 `chapter8b-lean.tar`，其 SHA-256 实测为 `55662338c76645af4db413ce54479915252794cd9e80d01b5a2f82255c4bfc07`。本报告只覆盖此包的下列模块及其实际依赖。表中路径相对 `StructureCompetition/Lean/StructureCompetition`，声明命名空间统一省略 `StructureCompetition.`。

|直接范围|模块数|原稿位置|
|---|---:|---|
|`Spacing.lean`、`Spacing/*.lean`|14|`SPACING.md` 7–57|
|`CubicMenus/` 中的 `Greedy*`、`Shortest`、`Slope`、`FirstMin`、`Bisection`、`PairMin`、`Comparisons`、`Search`、`Solver`、`Bottleneck*`|15|`CUBIC-MENUS.md` 3–144|
|`CubicArithmetic.lean`、`CubicArithmetic/*.lean`，含 `Driver`|7|`CUBIC-MENUS.md` 56–61、108–144、153–184|
|`CubicTransition/Profiles*`、`CubicTransition/EdgeProblem.lean`|12|`CUBIC-TRANSITION.md` 17–52、64–78、107–143、147–172|

## 网格引理

`Spacing.Problem` 允许容量 $k_N$、有限网格、最小菜单数量和依赖左右端标识的代价随 $N$ 改变。取 `minCount` 为零可允许空菜单，取一对应非空，取 $k_N$ 可强制用满。`Valid` 要求菜单点严格递增，端点与墙可重合。`Fine` 给出容量趋于无穷、最终有两端点和缩放后的舍入误差趋零。`Grid.lean` 另处理整数网格。

- `Confined` 要求每个固定代价上界最终统一控制全部缩放间隙。`BoundedMenus.confined` 从原稿的有界比较序列和逐序列条件推出这个统一版本。`Assumptions.boundedMenus` 在整组假设下给回有界菜单条件。`Family` 用积分严格递减及一对分居 1 两侧的值即可，允许左端极限无穷。`ThresholdLaw` 对正长度边和边上任意点给出统一的两条含余量蕴含。零长度的边对下界质量估计没有贡献，上界的分位点构造避免了零长度。
- `BoundedMenus` 中的“有界”指成本有固定上界。对本章的非负误差，这与绝对值有界一致。若取任意有符号成本，只控制绝对值有界的菜单序列会太弱。例如取正整数 $k=N$、网格间隔 $N^{-2}$、至少一个切点，通常代价为 $N|J|$，仅将左端整段 $[0,1]$ 和右端空段 $[1,1]$ 的代价设为 $-N$。取 $c_0=0,G_c=c$ 时有界缩放长度的阈值律仍成立。任何绝对值有界的菜单序列最终避开单点菜单 $\{1\}$，故最大缩放间隙有界。可是该单点菜单使最优值为 $-N$。原文按“有上界”理解即可排除这个问题。
- `eventually_good_menu` 用 $k+1$ 等质量段并保留舍入余量。`Assumptions.lower` 与 `upper` 夹出最优值。`spacing` 给出唯一积分水平、最终存在精确最优菜单和最优值收敛。对任意最终合法且代价趋于该水平的序列，实际数量除以 $k$ 趋于 1，按实际数量归一化的经验分布函数在整条实线上一致收敛。`Menu.countLE` 用非严格比较，端点处的原子没有被丢掉。
- `SequentialLaw.threshold` 验证序列判据足以推出阈值律。原稿 51–57 行的“等价”在原假设下不能反推。独立反例可取 $k=N$，网格间隔 $N^{-2}$，$s=N|J|$。当 $s\le 1/2$ 时令代价按 $N$ 奇偶取 0 或 1，否则令代价等于 $2s$。对每个 $c>1$，代价至多 $c$ 恰等价于 $s\le c/2$，积分为 $2/c$。等距菜单有界，任意有界代价也控制 $s$。然而首段取 $[0,N^{-2}]$ 时，缩放长度趋零，代价交替。冻结版 `Oscillation.threshold_not_sequential` 还把这种失败落实在每个 $N\ge2$ 都精确最优的菜单上。主引理本身不需反向蕴含。

## 有限三次问题与算法

原稿 `CUBIC-MENUS.md` 第 146–151 行固定维数下 $b\downarrow0$ 与直接取 $a=0$ 的差别属于 `CubicMenus/Limit*.lean` 的任务。本次 48 个直接目标不含这组文件。依赖闭包包括 `LimitRadial`、`LimitBound`、`LimitSignature`、`LimitCubic`，不含 `LimitTransition`。第 166–177 行 Python 平方类方法的域扩张证明也没有按原实现逐行移入 Lean，受审的命令行程序使用下述递归符号算法。

核对的几何问题为 $n\ge1$、$a>0$、$b=2a^3$，实对称或复 Hermitian 矩阵，实指数 $1\le t<\infty$。`CubicMenus.cubic_path_minimum` 适用于单位球面与闭球之间的任意紧测试集，正预算 $j$，证明严格递增且至多访问 $j$ 个位置的路径瓶颈最小值达到，并与 `W_R`、`W_M` 和两种保留原输入的表示最小值一致。`compact_presentation_comparison` 比较任意连续满射，恒等表示达到最小。扩展值允许无可用策略时的无穷情形。

1. `CutPath.pathCosts_eq` 核对左端反射 $n-\min T$、右端 $\max T$，只取相邻对。`endValue_isGreatest`、`gapValue_isGreatest` 把无正误差情形的 0 纳入可选值。一步间隙无正长度对，代价为零。`gapValue_optimum` 给出正瓶颈时质量恰为一、两侧同时取等的平谱见证，`endValue_optimum` 单侧取等。`private_sphere_unique_iff` 的严格不等式只针对其中指定的平谱目标。
2. 对 $w>0$，存在误差至少 $w$ 的对手用质量 $\le1$。要判定最坏误差至多 $w$，违反条件用质量 $<1$，恰等于一时须接受。`checkEnd_correct`、`checkEdge_correct` 保留这个方向。$w=0$ 走 `optimalCuts_correct` 和 `rationalCap_correct` 的专门分支，$N=\min(n,\lceil b^{-t}\rceil-1)$，最少数量 $1+\lfloor N/(n-N+1)\rfloor$。$N=0$ 和 $2N=n$ 时一个分量足够。`cubic_extended_advantage` 给出严格优势恰为 $2N>n$。
3. `realCost_hasDerivAt` 核对导数，`signCost_diff` 只要求下降段的前向差分单调，涵盖跨过连续极小点的最后一步。`sign_min_bracket` 用夹断后的两邻点控制首个整数极小值，实际 `firstMinBy` 用差分二分，平局取第一个，$p=0$、单点区间均包括。若两个独立极小点之和超出间隙 $g$，`bind_optimal` 与 `combineMin_correct` 在 $[g-v_0,u_0]$ 上二分，恢复 $v=g-u$，不对原约束 $u+v\le g$ 强制等号。
4. `greedy_iff` 和 `shortest_isLeast` 核对最大可用起点与最远合法跳跃、提前停止及最少点数。`solveBy_correct` 对正容差和正预算 $j$ 给出调用上界 $jL(3L+1)$，其中 $L=\lceil\log_2(n+1)\rceil$。`MassOracle` 每次比较涉及至多四个质量项。由此得到原稿的算术比较数量级，不包含任意精度整数运算的位成本。
5. `CubicArithmetic.algebraic_signCost`、`algebraic_pair_cost` 证明非负实代数输入与有理指数下各操作数仍为代数数。`quadratic_endpoint` 和 `quadratic_gap` 在 $t=2$ 保留非负根和判别式条件。可执行 `solve_game` 的输入是指数 1 或 2、正有理 $b$、非负有理 $w$ 和正预算，`height_has_parameter` 保证存在对应的实 $a$。返回列表有序、无重复、误差合格且最短，返回空选项表示预算不足。一般有理指数的可执行代数数比较器不在这一实现内。
6. `Radicals.lean` 用结构递归判断 $A+B\sqrt d$ 的符号，只在异号时平方，允许相同根、平方相关根和精确抵消。原稿 Python 采用平方类合并和逐次细分。这两种实现共用数学判据，Lean 的正确性证明从类型化数值输入开始。命令行解析、输出格式和历史 Python 实现另作运行测试。

## 相变函数及尚缺的连接

- 对任意 $t\ge1$，`criticalM_pow_le_two` 和 `criticalM_half` 保留 $M^{t+1}\le2$ 及取等情形。`criticalL_isGreatest` 的最大化区间为 $0\le s\le G$。无约束驻点 $(G-t\alpha)_+/(t+1)$ 超过 $G$ 时切到 $G(-\alpha)^t$ 一支。`critical_thresholds` 同时证明严格和非严格的逆阈值关系，覆盖 $G=0$、$x=0,1$、分段接点及正漂移下的零平台。`criticalL_slack` 对严格次优水平给出内点见证。
- `critical_total_small_positive`、`critical_total_small_nonpos`、`critical_total_large`、`critical_level_unique`、`critical_level_iff` 核对积分的两端行为，存在正归一化水平恰在 $\alpha<1/t$。`critical_zero_drift` 和 `critical_negative_drift` 分别覆盖 $\alpha=0$ 与 $\alpha\le-2I_t$，包含等号。$\alpha\ge1/t$ 时积分对所有正水平小于一，单凭这一事实推不出每个有限问题已经零误差。
- `fixedH` 取可行高度上确界。`fixedH_minimum` 和 `fixedH_unique` 只在 $0<x<1$ 断言开区间内的最小值达到且高度唯一。`fixedH_endpoints`、`fixedH_bounds` 和 `fixedH_joint` 将高度连续延伸到端点，界为 $(1-\zeta)^t/2$ 到 $(1-\zeta)^t$。参数范围包含 $0\le\zeta<1$。`fixedJ` 积分正，固定情形的分布按 $H/J$ 归一化。
- `critical_spacing`、`fixed_spacing` 仍以 `Fine`、`SequentialLaw`、`LongGapLaw` 为输入。`edgeProblem` 以精确有限边值的 $t$ 次幂乘给定倍率，`index_ratio`、`ratio_index`、`edge_facts` 核对正网格尺寸下的位置和边标识。当前包还没有将其最优值及每个合法菜单等同于矩阵问题并完成两种缩放下的局部极限、整数舍入和长间隙控制。故未把原稿 43–53、155–159 行的矩阵结论当作无条件结果。
- 原稿 128–140 行的 $I_1,I_2$ 特值和 $\alpha\uparrow1/t$ 等价式，196–210 行的 $\zeta$ 两端积分渐近，也不在这批函数定理之内。独立核对时，对 $I_1$ 取 $x=(1-\cos\theta)/2$，再取 $u=\theta/2-\pi/4$，积分化为 $\int_{-\pi/4}^{\pi/4}(1-\tfrac12\sec^2 u)\,du=\pi/2-1$。对 $I_2$ 取 $u=x^{2/3}/M(x)$，积分化为 $\tfrac32\int_0^1\sqrt{u(1-u)}\,du=3\pi/16$。这是本次纸面复算。

## 洁净构建与逐项审计

本次独立 WSL 目录解包后确认不存在项目 `.olean`。只链接已缓存的固定依赖，核实 `lake-manifest.json` 所列每个包的实际提交与跟踪文件状态，运行前后重新比较源文件摘要。编译器为 Lean 4.37.1，提交 `6be762c4573d467cf3159beda61a8e74cc269a36`，mathlib 为 `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`。依赖锁 SHA-256 为 `73f3652fd83cfbc77796adecb06d33d43b0cde2ef36cb9beff2ea9d7515b59c4`。

复现本范围可从 `Spacing`、`CubicArithmetic`、`CubicArithmetic.Driver`、`CubicMenus.Bottleneck`、`CubicTransition.ProfilesFixed`、`CubicTransition.EdgeProblem` 六个入口追溯本地导入，含 `public meta import`，模块名前均加 `StructureCompetition.`。在 `lake env` 给出的路径下逐源按依赖次序调用以下命令。`src` 为相对源文件路径，`obj` 为 `.lake/build/lib/lean` 中对应的 `.olean` 路径，需先建立父目录。

~~~bash
LEAN_NUM_THREADS=1 lean --trust=0 -DautoImplicit=false -DrelaxedAutoImplicit=false -o "$obj" "$src"
~~~

按相对路径升序，对每份 Lean 源码取原字节的 SHA-256，写为小写十六进制、两个空格、使用斜线的相对路径及 LF，连接全部记录再取 SHA-256。直接范围 48 个文件得到 `5a1990c8b415e04b278a71bdc6757f2feb8845960e67817e5d5db666705c14c9`，完整依赖 136 个文件得到 `ed701ebc5c4c6007bf5cdf9e1a1997a8cc703c95e158281b4975e3eabc010746`。

- 136 个模块在严格信任模式下逐个编译，无警告。只导入公开模块的 13 项外部重述也通过相同信任检查，包括完整分布函数、极小值、载荷比较次数和真实矩阵目标。
- 另用 `module` 和逐模块 `import all` 遍历环境的本地常量，对每个“模块、名称”组合运行 `collectAxioms` 和 `#print axioms`，核对名称、数量及依赖一致性。两种检查都只允许 `propext`、`Classical.choice`、`Quot.sound` 的子集。
- 完整范围 3842 条声明记录，其中 3096 条定理常量，按源码位置核对 1438 条具名证明。直接范围对应 1178、805、346。四对自动生成的 `eq_1` 在不同模块同名，分别属于 `IsOpenAtInTarget`、`openLocus`、`robustLocus`、`Spacing.role`。逐对比较类型及证明体一致，故总记录数按模块列出，唯一名称共 3838 个。

## 命令行和独立对拍

将 R 的 `cubic_menu.py` 和 `check_cubic.py` 放在 `Lean` 的父目录。`Driver.lean` 保留普通导入和元程序导入。实际用 `python3 -IB check_cubic_lean.py` 在编译后执行 `lake env lean --trust=0 --run StructureCompetition/CubicArithmetic/Driver.lean` 的批量与审计模式。

- 随包测试 600 局、5100 个端点、27800 条内部边、1200 次预算边界全部一致。$n=9,t=2,b=1/11$ 时，边 $(0,5)$ 在 $14/33$、其下 $10^{-18}$、其上 $10^{-18}$ 的通过标记依次为 1、0、1。含百万规模样例的完整输出摘要为 `a0a449d169eae143fd94daee30feab0a45b91eb3bdae77d3949dcb746f16f3dc`。
- 独立另取 542 局，包含 4380 个端点、20974 条内部边、2168 次预算检查。按全部正整数长度枚举，指数二时将总质量写作 $A+\sqrt B+\sqrt C$。设 $D=1-A$，严格违反恰在 $D>0$、$D^2-B-C>0$、$(D^2-B-C)^2>4BC$ 同时成立。再对所有合法前驱求最短路径。该基准不调用贪心或二分，也不导入原 Python 求解器。第一个独立对照检验了原 Python 的每条边的判定和最短数量，第二个对照检验了 Lean 的全部边判定、最终路径的有效性与最短性以及预算不足返回值。
- 第二组测试包含 $n=r^t$、$1\le r\le4$、$b+w=1/r$ 及其两侧 $10^{-60}$ 的有理扰动，另取 $w=0$ 和 $b=1/r$ 及其两侧。对每个最短长度 $j$ 还检验了预算 $0,j-1,j,n+3$。本次独立输出摘要为 `e58ce3271c3e8a468a50c7f65c87a80ca8e63e07b5dafc77979248d6850c5ef7`。预算零只作实现测试，`solve_game` 的数学陈述从正预算开始。

## 独立的来源核对与导入重放

我另在 Windows 上从冻结包逐文件读取源字节，重新解析本地导入，再按同一规则计算清单。入口、依赖闭包和清单摘要与 WSL 的独立解包目录相同。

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

本轮共 17 批，136 个模块各成功一次，无缺漏、重复、错误或警告。重放前后核对了 408 份本地对象分件的 SHA-256，均未改变。依赖目录只作读取。子进程最大驻留集为 2,649,444 KiB。

**验收意见**　通过本报告所列网格主引理、三次菜单有限优化和精确求解、相变函数及带假设的边极限定理。原稿中序列条件的反向蕴含由反例否定。固定和临界矩阵极限在这份输入中的缺项单列说明，后续冻结包另验。
