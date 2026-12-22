# 第八章临界折叠高度与一致边估计的第四关盲审

**验收范围**　本报告核对式 (3) 的矩阵极限、式 (4) 的整数边极限、式 (5) 的最小值及两种尺度下的统一估计。判定以修订后的 `chapter8f-lean.tar` 为准。旧版 `chapter8d-lean.tar` 有两个模块未完成导入重放，不能据此给旧包作整体验收。

## 来源与版本

先读 `084c682fdabdd61b3dacb44b6bfecb195a22f322` 的 `StructureCompetition/CUBIC-TRANSITION.md` 第 17–120、145–194 行，结合 `CUBIC-MENUS.md` 的整数质量判据和 `SPACING.md` 的网格引理，自行推导有界间隙的双侧估计、长间隙和端点情形，再查冻结包源码。我没有编写本批证明，也没有根据历史审计报告推断结论。先前两批的输入和判断分别记录于 `GRID_ARITHMETIC_BLIND.zh.md` 与 `TRANSITION_FIXED_BLIND.zh.md`。

| 冻结包 | SHA-256 |
|---|---|
| `chapter8d-lean.tar` | `f6a7c62cf51874f39d0da662dd930a118b7625dcf1eb8c6f5eee98a737e80a81` |
| `chapter8d2-lean.tar` | `961a206c6b80c95919f285d658c9a203d4ba34ae50180ed91a41b97cde48fba5` |
| `chapter8e-lean.tar` | `2201ab3544fd44c2191026f031043ce6bcdce51fa4a394ae8e09e9d27f44ea38` |
| `chapter8f-lean.tar` | `8dbc05cb1e2a5c4597ee69a50defdfd18efdea00fdb881739a09dfe8a672b88a` |

`8d` 相比 `8c` 的直接增量为 `CubicTransition/` 中 7 份 `Critical*.lean`、`FixedMinimum.lean` 和 `FixedUniform.lean`，另有根导出及公理入口。`8d2` 只变更核验脚本。上述九份在 `8e` 保持不变。`8f` 在 `CriticalScale` 增加 `edge_change`、`critical_edge_fixed`，并在该文件和 `CriticalLaw` 显式使用网格边的转换证明，同时更新打印入口。两种问题的合法边都只取决于相同网格、点序及预算。转换保留原菜单、边号、左右标志和端点，不要求两种成本相同。原有定理的假设与结论没有改变。下文名称省略 `StructureCompetition.CubicTransition`。

## 从整数测试得到临界边极限

设矩阵阶数 $n$ 最终为正，容量 $k\to\infty$ 且 $k/n\to0$，固定实数 $t\ge1$。记
$$
 x=p/n,\quad y=q/n,\quad G=k(y-x),\quad
 U=ku/n,\quad V=kv/n,\quad S=U+V,\quad r=t/(t+1).
$$
这里 $y$ 表示右端位置，原稿第 57 行的右权重为 $1-y$。设 $c=k^{t+1}w^t$。`criticalTerm_at_w`、`critical_factor`、`critical_pair_bound` 逐项换元后，内部候选的总质量是
$$
 (x+U/k)(1+z_U/k)^t+(1-y+V/k)(1+z_V/k)^t,\qquad
 z_U=\alpha+c^{1/t}U^{-1/t}.
$$
正整数长度给出 $U,V>0$，要求 $S\le G$。左边界用反射指标 $n-q$ 的单项，右边界用 $p$ 的单项。

### 必要条件

对可行的正水平，Bernoulli 下界给出
$$
 G-S\ \ge\ t\alpha(1-(G-S)/k)
       +t c^{1/t}\bigl(x U^{-1/t}+(1-y)V^{-1/t}\bigr).
$$
为统一两种漂移符号，我先将右端漂移下界改为 $t\alpha-|t\alpha|G/k$。源码中的 `enlargedGap` 等价地把 $G$ 放宽到 $G'=G+|t\alpha|G/k$，并在较大的区间 $[0,G']$ 取最大值。写 $m=x^r+(1-y)^r$，`critical_pair_upper` 用分配下界得到
$$
 c m^{t+1}\le
  \max_{0\le s\le G'}s\left(\frac{(G'-s-t\alpha)_+}{t}\right)^t .
$$
`critical_one_upper` 包含单侧版本。`critical_cost_upper` 以最大可行边值或零代入，因此在有限尺寸中无需除以可能为零的 $m$。当 $G$ 有界，$x,y\to X\in[0,1]$，$m\to M(X)>0$，这时再除以正数。`critical_eventually_below` 给出任意严格上界最终成立。没有假设优化长度有严格正的极限。

### 充分条件与取整

1. 若 $0<c<L(G_0,X)$，`critical_spare_split` 选正实数 $U,V$，既有 $U+V<G_0$，又有 $U+V+Xt z_U+(1-X)t z_V<G_0$。当 $X=0,1$，零权一侧仍预留小的正长度。$G_0<-\alpha$ 时极大值可能落在 $s=G_0$，严格次水平允许先把 $s$ 向内移动。
2. 用 $k/n$ 为步长分别向下舍入，所得整数最终都为正。`increment_tendsto` 由两条切线不等式夹出 $k((1+z/k)^t-1)\to tz$，允许 $z$ 随序列收敛、改变符号或为零。`critical_mass_iff` 在乘以 $k$ 后重排全部有限项，`critical_eventually_above` 利用两处严格余量保证长度及质量均可行。边界情形可舍掉无须使用的项。极限为零时直接用非负下界。
3. 对 $G\to\infty$，`critical_long_gap_law` 把两个缩放长度都取到趋于 1。`symmetric_mass` 只用增量正部作界，故对每个固定正水平，长度与质量约束最终成立。此处不曾假设 $G/k\to0$。
4. `critical_sequential_law` 对每个严格递增子序列及每种边标志成立。`edge_limit_uniform` 用有界缩放长度、左端位置的紧性和任意边内点的同极限，提升到值的一致估计。`fixed_cost_degenerate`、`criticalL_zero` 单独处理首尾切点贴墙，`critical_uniform_edge_law` 因而对每个实数 $B$、每个 $\epsilon>0$，最终同时覆盖全部合法且 $k(y-x)\le B$ 的边及全部 $z\in[x,y]$。`fixed_uniform_edge_law` 对 $0\le\zeta<1$ 给同样范围下的 $G H_{t,\zeta}(z)$ 估计。

边律允许任意实 $\alpha$。原稿式 (4) 的正部、受约束的 $G(-\alpha)^t$ 分支及 $G=-\alpha$ 接点均保留。$\alpha<0$ 时，有限个初始项的折叠高度可能非正，`critical_height_pos` 只承诺最终为正。$t=1$ 和 $G_0=0$ 不需额外分离假设。

## 矩阵、菜单和固定高度的最小值

- 只有在 $\alpha<1/t$ 时才求临界的正水平。`critical_edge_assumptions` 补齐细网格、长间隙、阈值律及积分条件，`critical_edge_spacing` 给出唯一 $c>0$ 满足 $\int_0^1 G_c(x)^{-1}\,dx=1$。
- `critical_matrix_limit` 允许任意阶数、预算序列满足上述极限条件。立方参数只需最终满足 $2a^3=n^{-1/t}(1+\alpha/k)$，其正性由等式推出。测试集只需最终紧且夹在单位 Schatten 球面与闭单位球之间。对实对称与复 Hermitian 矩阵，$k^{t+1}W_R^t$ 与 $k^{t+1}W_M^t$ 同趋于 $c$。对所有最终合法、非空、至多 $k$ 个切点且缩放代价趋于 $c$ 的序列，切点数除以 $k$ 趋于 1，经验分布函数在全实轴上一致收敛到密度 $1/G_c$ 的分布函数。这里的对象是整数切点集合。任意呈现中的分量及同标签重复计数另见 `MATRIX_FINAL_SUPPLEMENT_BLIND.zh.md`。
- $\alpha\ge1/t$ 的有限零误差已由先前的 `critical_zero` 处理，临界等号属于这一侧。这里没有交换固定参数极限与临界联合极限。
- `fixedMinimum` 先取开区间上的下确界。`fixed_trial_bounds` 对目标值至多 $B$ 的候选给出 $h\le B$、$xh\le sB$ 和 $(1-x)h\le(1-s)B$。若极限 $0<x<1$ 且 $h>0$，候选点不能逼近两端。`fixedObjective_walls` 允许权重与高度同时变化，折叠参数只需最终非负。`fixedMinimum_isLeast` 在内部权重、任意 $\zeta\ge0$ 和 $h\ge0$ 时保证最小值达到，$h=0$ 时全部分割同值 $\zeta^t$。
- `fixedMinimum_strict`、`fixedMinimum_atTop` 和 `tendsto_fixedMinimum` 核对严格递增、无穷远极限和联合连续性。$0\le\zeta<1$ 时 `fixedMinimum_eq_one_iff` 给出值为 1 恰在 $h=H(x)$。唯一性针对高度。没有从这里推断零高度时分割唯一，或在端点权重时开区间极小点必然存在。

### 有限边值的另算

下列计算独立取自式 (E)，在阅读本批实现之前完成。沿用了固定高度复核中已同逐对枚举交叉验证的有理数和根式比较。它们核对倍率、漂移符号、约束分支和两端，不作渐近定理的证明。

- $t=1$ 时，把内部候选值写成 $[1-b(n-g+u+v)]_+/(2+p/u+(n-p-g)/v)$，边界只保留 $[1-b(n-g+u)]_+/(1+(n-g)/u)$。取 $n=k^2$，$k=100,200,400,800,1600,3200$，$\alpha=-2,-1,-1/2,0,1/2,1,3/2$，$G=0,1/4,1,3/2,2,3,4$。正 $G$ 取 $g=Gk$，零极限时内部取 $g=25$、边界取零。内部边取 $p=x(n-g)$，$x=0,9/25,16/25,1$，另算左右边界。1764 个有理数样例中每组 $k$ 上的 $k^2W_{\rm edge}-L(G,x)$ 最大绝对值从 $1600/3341$ 降到 $51200/3413341$。每组都覆盖 48 个受约束分支、18 个接点及 36 个正长度的零平台样例。
- $t=2$ 时，取 $n=k^2$，$k=108,432,1728,6912$，$\alpha=-2,-1,-1/2,0,1/4,1/2,1$，$G=0,1/2,1,2,3,4$。正 $G$ 时 $g=Gk$，零极限时内部取 $g=18$、边界取零。内部边取 $p=x(n-g)$，$x=0,1,1/2,1/9,8/9$，另测两端。这些点的 $M^3$ 分别为 $1,1,2,125/81,125/81$，因此 $L$ 为有理数。对正测试水平写 $w^2=c/k^3$，将每项质量展开成有理数加平方根。按一侧长度递增保留最小质量，用两次带符号检查的平方完成精确判定。每组 294 个样例中，$k^3 W_{\rm edge}^2-L(G,x)\in[-1/40,1/40)$ 的个数依次为 220、281、290、294。一些小尺寸样例仍在区间外。这项检查没有假设统一的有限尺寸误差率。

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

### 原包保留记录与验收判定

- `8d` 在独立空目录完成了 146 个模块的逐源编译、231 个公开公理打印和 3441 条完整公理记录核对。其直接 11 文件来源清单为 `a55e76a97210cc80700805b6f713ccaf1e1070581fa15d82611a7757a5004e65`，完整 146 文件清单为 `f842a9657d3d8c8dcfba42b6ec885ded46ca16e40a36d500f317d556bdfe0d84`。旧版 `CriticalScale`、`CriticalLaw` 因另一路复验报告重放内存增长，在本轮旧版重放前明确排除。旧版余下 144 项分 18 批全部成功，438 份对象分件摘要未变。该记录只说明其余模块各自在导入环境中的重查结果。
- 对 `8f` 的公开入口另写 10 项独立重述，展开临界倍率、积分、误差、数量和全实轴分布的量词，核对两种边的一致估计及最小值。另取 $a=(b/2)^{1/3}$，在任意合格序列上将两个极限分别实例化到单位球面和闭单位球，再用水平唯一性确定同一常数。全部经 `--trust=0 -DwarningAsError=true` 检查，无诊断。

**验收意见**　修订版直接目标及其依赖全部通过本轮独立复验。原稿临界正水平的两种矩阵极限、切点分布和固定参数的最小值性质已接通，未观察到须额外假定的整数边极限或取整余量。
