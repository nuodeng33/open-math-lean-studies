# 第八章固定折叠高度、精确覆盖及积分常数的第四关盲审

## 范围

本次从 `084c682fdabdd61b3dacb44b6bfecb195a22f322` 的 `StructureCompetition/CUBIC-TRANSITION.md` 重新列出目标，结合同版 `SPACING.md` 和 `CUBIC-MENUS.md` 核对误差定义。先验推导包括两种端点、零间隙、长度约束、严格计数、两次积分代换和对漂移的一阶恒等式。本人没有编写受审证明，未以历史审计结论作依据。

待验 `chapter8c-lean.tar` 的 SHA-256 为 `8247f7cea017ee660ebbd03a914fa72f2b815bbb080e93c338c796b95677acb7`。与 `chapter8b-lean.tar` 的 `55662338c76645af4db413ce54479915252794cd9e80d01b5a2f82255c4bfc07` 比较，Lean 文件新增 19 份，只有 `StructureCompetition/CubicTransition.lean` 和 `Audit/AxiomsCubicTransition.lean` 两个既有文件更改。新增 19 份为 `Fixed*.lean` 九份、`Integrals*.lean` 五份和 `Allocation`、`Coverage`、`PathGrid`、`PathValue`、`Transfer`。沿这 21 个文件向上追溯，全部 116 个本地依赖与先前冻结包逐字节相同。以下声明省略 `StructureCompetition.CubicTransition`。

## 原始断言和实际证明

|原稿行号|对应结论与边界|
|---|---|
|3–25、55–64、174–179|`path_of_valid`、`pathCosts_iff`、`value_eq`、`optimum_eq`、`cubic_optimum_eq` 连接整数切点路径、合法网格菜单、两种矩阵误差。归一化用正尺寸和非负倍率，允许切点落在 0 或 1。|
|9–13、49–53|`high_fold_count`、`high_fold_zero`、`critical_zero` 适用于任意正整数 $n,k$ 及 $t\ge1$。当 $n^{1/t} b\ge1+1/(tk)$，两种原生误差都为零，包含临界等号。|
|80–98|`critical_weight_lower`、`critical_weight_optimal`、`critical_weight_slack` 给两权重下界、内点最优分配和含端点的严格近似分配。长度始终正，端点没有把零长项代入负指数。|
|122–143|`criticalI_one`、`criticalI_two`、`criticalM_integral`、`critical_moment_identity`、`critical_levels_first_order`、`critical_drift_asymptotic` 给积分常数和从左侧趋近 $1/t$ 时的渐近展开。|
|145–195|`fixed_sequential_law`、`fixed_long_gap_law`、`fixed_edge_spacing`、`fixed_matrix_limit` 给出固定 $0<\zeta<1$ 情形的无条件矩阵极限、数量饱和和经验分布。`CutLimit.of_menuErr` 允许直接用每个有限菜单的真实矩阵误差表达渐近最优性。|
|196–210|`fixedH_zero`、`fixedJ_limit_zero`、`fixedH_limit_one`、`fixedJ_limit_one`、`fixedJ_asymptotic_one` 分别处理两个单侧常数极限。没有将固定参数极限与联合极限互换。|

### 从有限对象到极限

1. 对非空整数集合 $T\subseteq\{0,\ldots,n\}$，依次取 $p/n$。左边界用 $n-\min T$，右边界用 $\max T$。靠墙切点产生带标识的零长度边，未被误当作内部空隙。`Tracks` 只比较有意义的节点，越界的辅助函数值可以任意。`pathCosts_iff` 连接所有原始边值，`value_eq` 证明最大值等于倍率乘菜单误差的 $t$ 次幂，`empirical_eq` 用实际切点总数作分母，并保留位置等于查询值的原子。
2. `fixedHeight` 为 $\zeta n^{-1/t}$，整个问题按 $k W^t$ 缩放。对有界的 $G=k(y-x)$，令 $\rho=x+1-y$。上界重写为
   $G\,H_{t,\rho^{1/t}\zeta}(x/\rho)/\rho$。由于 $k\to\infty$，$\rho\to1$，分母最终为正。`fixed_cost_upper` 分开处理两端和内部，允许 $G$ 趋零，并未假设所有候选分配都有正的极限长度。
3. 任给 $0<c<G H_{t,\zeta}(x)$，`fixed_spare_split` 构造两段正长度，总长严格小于 $G$，质量也严格小于一，包括 $x=0,1$。`fixed_round` 在 $k/n$ 网格向下取整，保证长度最终正。`fixed_eventually_above` 保留余量，`fixed_eventually_below` 给另一侧，`fixed_sequential_law` 沿任意严格递增子序列成立。若缩放间隙无界，任给正水平取两段等长且大于 $c/(1-\zeta)^t$，`fixed_long_gap_law` 得到发散。两条关键输入均已在有限边模型中证明。
4. `fixed_matrix_limit` 量化任意尺寸序列 $n_i$ 最终为正、容量 $k_i\to\infty$、$k_i/n_i\to0$、参数 $a_i$ 最终为正且 $2a_i^3=\zeta n_i^{-1/t}$。紧测试集只需最终夹在该 Schatten 单位球面与闭单位球之间。实对称和复 Hermitian 均适用。两种 $k_iW^t$ 均趋于 $J_t(\zeta)>0$。对所有最终非空且位置数不超过 $k_i$、缩放误差趋向同一极限的切点集合，实际数量除以容量趋于一，经验分布函数在实轴上一致收敛到密度 $H/J_t$ 的分布函数。没有要求预先等距、恰取满容量或逐项最优。这里量化的是整数切点菜单，未给任意表示的参数额外指定切点。
5. `fixed_edge_spacing` 还允许 $\zeta=0$。真实矩阵极限定理严格要求正的 $\zeta$，避免把 $a=0$ 时合并的分支当成正折叠高度的菜单。`CutLimit.of_menuErr` 使用依赖类型的非空证明，因而要求每一项菜单非空。`CutLimit` 本身只需最终非空，有限个初始项可任意补为非空菜单。

### 常数、临界分配和等号

- 令 $r=t/(t+1)$。对 $x,y\ge0$ 及 $U,V>0$，分配下界为 $(x^r+y^r)^{1+1/t}(U+V)^{-1/t}$。这是对凸函数 $z^{1+1/t}$ 取权重 $U/(U+V),V/(U+V)$ 的直接结果。内点按 $x^r:y^r$ 取等。端点只能在严格余量内逼近，`critical_weight_slack` 保留这一差别。
- 对 $\alpha\ge1/t$ 的零误差，Bernoulli 给出 $nb^t\ge1+1/k$，而可超阈值的整数个数 $N$ 满足 $Nb^t<1$。因此 $N<k(n-N)$，可推出所需的 $1+\lfloor N/(n-N+1)\rfloor\le k$。对 $b^{-t}$ 恰为整数时的严格不等号尤为重要。
- 对 $\alpha\uparrow1/t$，取 $z=c^{1/(t+1)}$。此时 $G=t\alpha+(t+1)zM$，归一化给出
  $1-t\alpha=(t+1)z\int_0^1 M/G$。$M\ge1$ 蕴含 $(t+1)z\le1-t\alpha$，故 $G\to1$。由 $\int_0^1 M=2(t+1)/(2t+1)$ 得到 $z/(1-t\alpha)\to(2t+1)/(2(t+1)^2)$。`critical_levels_first_order` 自行给出所有 $\alpha<1/t$ 的唯一正水平，未要求先假定水平曲线可微。
- $I_1=\pi/2-1$ 可由 $x=(1-\cos\theta)/2$ 化简。$I_2$ 用 $x=u^{3/2}/(u^{3/2}+(1-u)^{3/2})$，变换后为 $\tfrac32\int_0^1\sqrt{u(1-u)}\,du=3\pi/16$。两端使用闭区间上的正分母及导数证明。与前一冻结版相比，这两式现在已有 Lean 定理。
- $\zeta\downarrow0$ 时 $H_{t,0}(x)=(\sqrt x+\sqrt{1-x})^{-2}$，所以 $J_t(\zeta)\to\pi/2-1$。$\zeta\uparrow1$ 时对 $H/(1-\zeta)^t$ 取切线界，严格次水平再取可行分配，两向夹出极限 $M^{-t-1}$。`unit_integral_limit` 用共同可积上界 1，得到 $J_t(\zeta)/((1-\zeta)^tI_t)\to1$。

## 保留项

该快照的 `criticalProblem` 定义了临界倍率 $k^{t+1}$。对固定 $\alpha<1/t$，`critical_spacing` 仍需该问题的 `SequentialLaw` 与 `LongGapLaw`。`Allocation.lean` 提供分配不等式及其余量，`Transfer.lean` 提供将已知极限转给矩阵的工具。原稿第 43–49 行式 (3) 的联合极限及对应实际切点分布，在这份包内仍需从整数质量判据推出两条边极限。单靠参数趋于端点时的积分常数不能补上。

## 独立复现和交叉检查

本次使用另一个空的 WSL 工作目录，确认解包后项目 `.olean` 数为零。与上一包只共享固定的工具链及外部依赖，重新从源文件建立所有 137 个本地模块。Lean 4.37.1 的提交为 `6be762c4573d467cf3159beda61a8e74cc269a36`，mathlib 为 `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`，依赖锁 SHA-256 为 `73f3652fd83cfbc77796adecb06d33d43b0cde2ef36cb9beff2ea9d7515b59c4`。

复现范围以 `Audit.AxiomsCubicTransition` 为根，沿全部本地导入追溯，包括 `StructureCompetition.CubicTransition` 的公开导出。在 `lake env` 提供的路径下按依赖顺序对每份源码执行 `lean --trust=0 -DautoImplicit=false -DrelaxedAutoImplicit=false -o "$obj" "$src"`。`obj` 对应本地 `.lake/build/lib/lean` 下的模块路径。实际逐份检查退出码与诊断，比较运行前后的源文件摘要、依赖提交及跟踪文件状态。

按使用斜线的相对路径排序，对每份 Lean 文件将源码 SHA-256 小写十六进制、两个空格、相对路径和 LF 拼为一行，串接后再取 SHA-256。新增及更改的 21 个模块得到 `b0dba5f9d475eb0ec6e42d737e80c3f30826b71d871e28709b6b0a042a9f3311`。完整依赖闭包 137 个模块得到 `30766c3f4089bdd355c17a127990f21f26e0aac85625de808231c2a827062190`。

本次另作下列有限检查。

- 取 $1\le n\le128$、$1\le k\le64$、整数 $1\le t\le4$，在高折叠临界等号处用精确有理数 $b^{-t}=n(tk/(tk+1))^t$ 枚举 32768 组。479 组恰在向上取整的整数断点，2652 组所需最少切点数等于给定预算，全部满足最少切点数不超过预算。
- 对 $1\le n\le9$ 的 2035 个非空切点子集，比较按切点集合和按含墙节点序列生成的两端及内部边，逐个核对每个网格点与半格点的经验计数。覆盖单点菜单、同时选择两墙、单步间隙和两端空边。
- 另以 $t=1$ 从式 (E) 解出有限边值。对内部边取 $r=n-p-g$，每对正整数 $u+v\le g$ 给出的候选值为
  $[1-b(n-g+u+v)]_+/(2+p/u+r/v)$。对两端只需 $[1-b(n-g+u)]_+/(1+(n-g)/u)$。我用两种方法复算。第一种枚举所有整数对。第二种在固定 $s=u+v$ 时，以 $p v(v-1)\le r u(u+1)$ 定位首个最优 $u$，必要时取右端 $s-1$。对 $n=1,\ldots,16$，所有间隙和起点及 $nb\in\{1/3,1/2,1,3/2,7/3\}$，6280 次有理数对照全部相同，包含无可行整数对时取零的边界。
- 对 $k=100,200,400,800,1600,3200$，取 $n=k^2$ 和 $nb=\zeta\in\{1/4,1/2,3/4\}$。测试 $G=0,1/4,1,3/2,2,3,4$，正 $G$ 取 $g=Gk$，零极限时内部间隙取 25、边界取零。内部取 $p=x(n-g)$，$x\in\{0,9/25,16/25,1\}$，另测左、右边界。此时式 (5) 直接给出 $H=(1-\zeta)/(\sqrt{x}+\sqrt{1-x})^2$。对照 756 个精确有理数结果，每组 $k$ 上的 $k$ 倍边值与 $GH$ 之间的最大绝对差从 $600/3341$ 减至 $19200/3413341$。这些数值用于核对缩放与两端，不代替极限证明。
- $t=2$ 时，质量展开为 $A+\sqrt B+\sqrt C$，均为非负有理数及其平方根之和。我用整数平方比较两个单项，在遍历 $u$ 时保留 $v\le g-u$ 的最小项，再用两次平方核对总质量。与全部正整数对直接比较，在 $1\le n\le15$、全部正间隙和起点、$b\in\{1/6,1/3,1/2,2/3,4/3\}$、$w^2\in\{1/256,1/8,1/4,7/30,2\}$ 上 17000 次判定一致。
- 以 $k=108,432,1728,6912$、$n=k^2$ 测试两端和 $p=x(n-g)$ 的内部边，$x=0,1/2,1$，$\zeta=1/4,1/2,3/4$，$G=0,1/2,1,2,3,4$。正 $G$ 时 $g=Gk$，零极限时内部取 $g=18$，边界取零。在两端及 $x=0,1$ 处 $H=(1-\zeta)^2$，在中点 $H=(1-\zeta)^2/2$。各组 90 个边值中，$kW_{\rm edge}^2-GH\in[-1/40,1/40)$ 的个数依次为 81、90、90、90。第一个尺寸中仍有 9 例超出该区间，极限断言没有许诺固定有限尺寸的误差界。

### 本轮检查结果

- 137 个模块逐项编译，未见警告。按源码重新生成的公开证明列表与 `Audit/AxiomsCubicTransition.lean` 一致。该列表中 181 个 `#print axioms` 全部通过。
- 用 `module` 加逐模块 `import all` 读取本地声明，包括私有和自动生成部分。每一项均用 `collectAxioms` 与 `#print axioms` 两种方式核对名称和公理集合，只使用 `propext`、`Classical.choice`、`Quot.sound` 的子集。完整范围共 3358 条“模块、名称”记录，其中 2841 条定理常量、1418 条源码具名证明。直接范围为 192 条记录、175 条定理常量、105 条具名证明。五对自动生成的 `eq_1` 在不同模块同名，逐对核对类型和证明体相同。公开列表包含先前的相变函数证明，与 105 条新增具名证明的统计范围不同。
- 另写 10 个只导入 `StructureCompetition.CubicTransition` 的临时外部重述，逐项直接调用，`--trust=0` 无诊断。除展开分配、积分、临界等号和极限量词外，还在任意满足尺寸与预算假设的序列上显式选取 $a_i=(\zeta n_i^{-1/t}/2)^{1/3}$，分别实例化单位球面与闭球。确认紧致性和参数存在性不要求额外的渐近假设。外部重述用于本次审查，未加入待验包。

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

本轮共 18 批，137 个模块各成功一次，无缺漏、重复、错误或警告。重放前后核对了 411 份本地对象分件的 SHA-256，均未改变。依赖目录只作读取。子进程最大驻留集为 2,646,668 KiB。

**验收意见**　通过固定折叠高度下的两个矩阵误差极限、切点分布、临界以上的有限零误差、积分常数及漂移渐近。临界正水平下的无条件矩阵极限需要后续冻结包的整数边估计，本报告没有把它提前计入。
