# 第一章原始模型与基础定理的第四关盲审

本次只验指定快照中已给出的命题。我没有参与这批 Lean 证明的编写。先从固定的原稿、相关 README 和原 `MatrixFormal` 重列目标，随后读取待验源码和运行脚本，未以历史审计报告为判断依据。原稿中的历史优先权、外部文献版本解释、浮点性能和稳定性不在本次复核内。

## 版本及复现范围

|输入|固定标识|
|---|---|
|数学原稿 R|`084c682fdabdd61b3dacb44b6bfecb195a22f322`|
|R 的 `MatrixFormal` 树|`6e996dd0fe31e449994d1fc7e078f471beb252dc`|
|待验代码 P|`a5a198e1b220c489102b2731ae0338fdfc3c084d`|
|P 的 `Monograph/Legacy4371` 树|`7adeaab96b2b309a7cd7da74acf60d208a0df6de`|
|P 的 `Monograph/Lean/LocalConvexity.lean` 文件对象|`c2ad73165d92145e13d6e3a5a2d74823f155748a`|
|Lean|4.37.1，`6be762c4573d467cf3159beda61a8e74cc269a36`|
|mathlib|`58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`|

所引研究文件均相对于 R 的 `MultiplicationBudget/`，行号按原始文件计。下表的核心声明和连接声明默认位于 `MultiplicationBudget` 命名空间。原始 `MatrixFormal` 供来源核对，本次重建的是 P 的 4.37.1 移植，不对旧编译器作复验声明。

按仓库相对路径排序，每份 Lean 文件记录小写 SHA-256、两个空格、带正斜杠的相对路径及 LF，再对连接的清单取 SHA-256。WSL 的导出文件和 Windows 的 Git 原始对象分别计算，结果一致。

|范围|文件数|清单 SHA-256|
|---|---:|---|
|旧核|128|`ad42500f614471a216c4320c8ca42f6f8ac48a00a38f528589aa93f681b47611`|
|连接层含 `LocalConvexity.lean`|18|`4e73ef16e058dc80d8baf466faf12347b796b851bb512f16bc51b9025a952f6a`|
|以上合并并重新排序|146|`cb50dd5fcfb13b485aa7ac5619053244d1498dfade27cb81972c9d1a3cdee801`|

## 原稿目标与形式化范围

|原稿|验收目标及对应声明|
|---|---|
|`degree30/manuscript.tex` 40–73、121–168|每个实多项式恰为 30 次时最少六乘，恰为 31 次时最少七乘。`minimal_cost_degree_thirty` 与 `minimal_cost_degree_thirty_one` 各自同时证明构造和对任意程序长度的下界。`no_degree_29_at_most_six` 和 `no_degree_31_at_most_six` 允许元素次数均不超过 1 的任意初始线性空间。|
|同稿 74–120|`Degree30.Paper.center_error`、`contraction`、`displacement`、`injective_preconditioner`、`solution` 核对表中分子与闭边界。`Degree30.chart_computes`、`Degree30.all_near_monomial` 及输入输出伸缩把列表卷积接回实际程序。|
|同稿 169–221|`five_products_cover_degree_sixteen` 覆盖首项系数任意非零的 16 次多项式。`six_products_of_odd_coefficients_zero` 仅对 32 次且所有奇系数为零的目标给出六门上界。两者均无最优性主张。|
|同稿 222–254|`degree31_ambient_border` 对每个 31 次 $q$ 给出正半径，所有 $0<\lvert s\rvert<\delta$ 的 $q+sX^{32}$ 都恰为 32 次并可用六乘，保留所有低系数。`leading_zero_hyperplane_in_degree32_closure` 覆盖 33 维坐标中整个最高坐标为零的超平面，包括零向量。|
|同稿 255–308|`FullRealClosure.degree_le31_mem_euclidean`、`degree_le32_mem_zariski` 对任意次数不超过相应界的实多项式成立。`real_conjecture_5_2_fails` 排除全输出两种闭包最大值为 30。最大值仅给下界 31、32。|
|同稿 309–347|`six_products_large_cubic_explicit` 中 $\kappa=-788978928213/70368744177664$，$\varepsilon=2^{-26}$。`CubicTail.scaleFor` 的最大值跳过三次项，`withCubic` 用 $b$ 替换原系数。充分条件为 $\lvert b\rvert>\lvert\kappa L\rvert A^{29}$，允许 $L$ 任一非零符号和 $b$ 两条尾部，无端点或中间覆盖结论。|
|同稿 56–73、`degree32/classification.md` 49–61|`Upper.fails_same_degree_density` 对所有 $r>32$ 成立。`dSix_eq_thirty_or_thirty_two` 对实际同次上确界给出二选一，`Classify32.dSix_eq_32_iff_three_charts` 给出等价判据。没有用“缺 31 次”代替更高次数的排除。|
|`degree32/classification.md` 3–61|`Classify32.cover_with_hypersurface`、`dominant_subset`、`six_dense_iff_three_charts` 在首项非零的 33 维系数域量化所有输出。`Rank32.exact_degree_open_image` 对三图分别给非空开集，`coefficient_derivative_rank` 和连接层 `full_jacobian_rank` 分别给 33 列与 35 列导数秩。|
|`degree32/taylor_exp/manuscript.tex` 32–128|`Taylor32.exact_cost` 核对 $\sum_{j=0}^{32}X^j/j!$ 本身的精确最小成本。`Taylor32.normalized_near`、`Taylor32.covers`、`Taylor32.six_products` 处理仿射变换和恢复。`TaylorLower.five_centered_square`、`Taylor32.no_square_error_le_fourteen` 排除任意五门程序，包括存在冗余门的情形。|
|`README.md` 29–36，`general-degree/BELLMAN.md` 3–13|`seven_products_cover_degree_thirty_two` 覆盖全部 32 次目标。`Degree32Cost.seven_iff`、`dSix_eq_30_iff_closed_rational_cube` 把开缺口转成有理中心、正有理半径的闭立方体。`AlgebraicBoundary.D_six` 证明无非零有理恒等式的同次边界为 32。|

## 反向检查与边界

- `inputs ℝ` 是 $1,X$ 的实线性包。`Computes.finish` 接受当前空间的任一元素，`gate` 将两个任取元素的乘积加入原空间。按门数归纳，当前空间恰由初始项和全部先前乘积张成，每次取元素对应免费实线性组合。程序允许常数、零、冗余门、中间升次和抵消。`Computes V n p` 计入 $n$ 个门位，预算用 $\exists n\le m$。此次基于此归纳定义核对成本语义，未另设矩阵程序语法或声称验证具体矩阵软件。
- 次数剪枝来自乘积次数至多相加。`natDegree 0 = 0` 使旧 `Upper.coefficientOutputs 0` 允许零多项式。通用 `AlgebraicBoundary.exactOutputs` 在所有次数都额外要求首项非零。`dense_zero`、`exact_of_positive`、`dense_six_iff` 单独处理了这个差别。常数层无除以零的步骤。
- `SixDenseAt` 的近似项恰为目标次数。`FullRealClosure.outputs` 则允许每个至多六乘的实输出，`output_degree_bound` 将其自动限制到 64 次，`coeffs_injective_on_ambient` 消除截断歧义。全输出 Zariski 闭包遍历的是实系数的 65 变量多项式。`NoIdentity` 遍历的是有理系数的同次关系。`degree31_comparison` 同时检验同一目标的两种近似行为。
- 六门次数覆盖的内部辅助函数 `safe` 将原始有序因子对改为只检查 $a\le b$。`safe_sound` 在反向分支先用乘法交换律，再以交换后的真实因子维护历史见证。我另按两种遍历重算 0 到 6 门，六门在上界剪枝后分别有 342 和 126 个叶结点。两者保留的大于 28 的必要次数均为 $\{30,32,33,34,36,40,48,64\}$。该必要集合不提供逐次充分构造。
- `Classify32.gate_split` 通过空间包含传给子问题，覆盖降次、常数门和不足六门的填充。`DualEight` 检查重复八次枢轴和冗余方向，`depth_sound`、`high_coefficient_relation` 处理最高十个系数，`overshoots` 在最后乘积度数过高时排除不合法的使用。三条路径的末两门依次为 $(4,12),(16,16)$，$(8,12),(12,20)$，$(12,12),(8,24)$，公共前缀为 $2,4,8,12$。全图允许 35 个实权重独立变化，活动列只用于局部秩证书。
- 覆盖定理的量词为存在一个固定非零实多项式，使任意六门预算内的 32 次输出属于三图并集或该多项式的零集。由此可去掉三图外的输出而不改变稠密判据。该析取允许两项同时成立，不能据此断言给每个带标签的历史都单独证明了维数界或唯一标准形。实开像只要求像含有非空开集，不保证整个像开或稠密。
- Taylor 上界先处理 $32!\,T_{32}(24X-1)/24^{32}$，区间包含精确目标并反向代换。下界从五门 32 次强制连续倍增得到中心首一平方误差次数至多 14 的必要条件。Lean 给唯一候选根验算 16 至 32 次系数，再检查 15 次不相等。即使误差恰为零也受该排除约束。少于五门可补零门。此论证没有假设程序落入某个特定图。

## 独立算术复核

原稿四份 `certificate.json` 的 SHA-256 均与其文末记录吻合。对每份原始证书执行 `python3 -IB` 的随附验证器，保留断言。另以整数上下端点重写卷积和区间乘法，直接从证书读出门序和坐标，独立生成区间表，与 P 中的 `MultiplicationThirtyData`、`Degree31BoundaryData`、`Degree32CubicData`、`Taylor32Data` 比较。30 次证书的 48 位整数左移 32 位以统一分母，活动坐标按原索引顺序对应。中心、槽位、预条件矩阵 4228 个整数、斜率 4228 对端点、中心输出 130 对端点全部符合。

设 $S=2^{80}$。下表后三列均列出以 $1/S$ 为单位的分子。位移一列按原始验证器分项向上取整。系数误差按最大绝对值计，包含最高系数。

|目标|源半径|目标半径|中心预条件残差|收缩上界|位移上界|
|---|---|---|---:|---:|---:|
|$X^{30}$|$2^{-31}$|$2^{-56}$|3066595643|150535536026752455641|75482991212|
|$X^{32}+X^{31}$|$2^{-23}$|$2^{-38}$|117354|564658619451106653598995|114875362513244308|
|$X^{32}+\kappa X^3$|$3/524288$|$2^{-26}$|2136|580226194220600339741156|6731077574324244995|
|归一化 Taylor 的舍入向量|$2^{-42}$|$2^{-80}$|3474|28787868873310678|10178|

交叉核对时先把残差、预条件矩阵行和乘目标半径、收缩上界乘源半径通分相加，再整体向上取整。三次系数行得到 6731077574324244994，比分项取整小 1。两者都低于源半径分子 6917529027641081856。四张预条件矩阵清除分母后模 101 均满秩。

Lean 通过 `MatrixCertificates.Dyadic.roots_of_raw` 证明闭盒自映、严格收缩和方程可解，利用割线误差证明预条件映射单射。卷积接回全部多项式系数，超出给定维度的项用次数界验证为零。31 次边界证书内部可用残差 $2^{17}/S$、收缩 $1/2$，稀疏三次项证书内部可用残差 $4096/S$、收缩 $1/2$、预条件范数 $\le190$。表中这些更紧的数字由独立算术复核，冻结版的 Lean 主定理证明了原稿的整个目标闭盒。30 次原稿精细常数在 `Degree30.Paper` 中另有直接证明。最小成本定理实际通过旧的 `Degree30.all_near_monomial` 连接，精细证书的 `Paper.solution` 是独立增强。

其他交叉检查如下。

1. 从 $\{0,1\}$ 出发，按非降序选择因子次数，保留每次严格增大、最后恰为 32 的六步路径，区分同和数的不同分拆。共有 20 条。按原稿的参数上界、$6\times6$ 修正和高十系数约束重算，另 17 条的上界至多为 32。
2. 取原稿种子 1 对应的 35 个整数，在 0 至 32 各点对第 0 至 28、31 至 34 列分别计算
   $\big(F(z+101 e_j)-F(z)\big)/101\bmod 101$。计算函数值时只需模 $101^2$，因为整数系数多项式的二次以上增量均被 $101^2$ 整除。逐项比对三个 `MultiplicationRank32Cert*` 表的 3267 个矩阵元，无差异。整数消元得到采样行列式模 101 为 35、85、83。除以 Vandermonde 行列式 $\prod_{j=0}^{32}j!\equiv87$ 后，系数子式依次为原稿的 48、30、59。该检验只证实下界，排除其他路径另需上面的论证。
3. 独立代入 16 次首一构造，恢复 $Y^{16}$。依原稿排列 $D^2,2CD+E,CD,D$ 的平移列，16 阶系数矩阵的整数行列式为 $-2^{46}$，模 101 为 19。Lean 验的是加入输出比例后的 17 点实程序，两条路线的参数化有别。
4. 按二项式展开计算归一化 Taylor 的 33 个有理系数，各舍入误差都不超过 $1/(2S)$。按平方根系数递推得 $b_{17}=-4514400312954241/277326388342554624$，故候选平方的第 15 次系数残差 $2b_{17}$ 非零。Lean 直接证明残差非零，没有把这个分数另作 Laurent 级数定理。

## 对连接层作出的判断

- `general-degree/BELLMAN.md` 的边界定义要求真实权重和有理系数恒等式。`DegreeSixAlgebraic`、`RationalHighObstruction` 先证最大值存在以及 $d(m)\le D(m)$。`Connections/FullJacobian.lean` 对三类 35 权重程序使用链式法则，从活动子式秩 33 得到全导数秩 33。
- `general-degree/TWO-HOLES.md` §§1、2、5 的单缺位构造在这里取 $d=5$。`OneHole.all_but_one` 允许每个 20 次目标沿 $X^9$ 扰动时例外至多一个值。`covered_twenty` 避开例外同时任意逼近，最高系数保持不变。`FiveUpper.rational_obstruction` 排除所有高于 20 的同次无关系情形。`SmallBudgets` 和 `DegreeTwenty` 给出 $m=0,\dots,5$ 时 $d,D$ 共同为 $1,2,4,8,12,20$。这里没有证明所有 20 次目标在零扰动时都恰可达，也没有证明任意 $d$ 的单缺位结论。
- `GeneralChain.four_times` 对任意 $k>0$ 的 $4k$ 次目标用 $k+1$ 门，先生成到 $k$ 次的全空间再用两门。`FiveUpper.uniform_obstruction` 用前三门压缩证明 $m\ge3$ 时 $D(m)<m^2$，只涉及 `general-degree/KHAN-SIEVE.md` §1 的基础计数。`SecondTerm`、`SecondTermInputs` 对 `general-degree/SECOND-TERM.md` 式 (1) 验证三种表述的等价和所需上下界之间的蕴含。`ExactThrough` 与 `RationalObstructions` 仍是实质性的前提。
- `MF25.LocalConvexity.Circuits` 以 `general-degree/TYPICAL-COST.md` §§1–3 的首项非零子空间定义 `E`、`H`，`mem_relative_closure`、`no_gap_iff` 核对相对闭包。`FiniteWindows` 给出的无条件界仅为 $D(7)\le46,D(8)\le61$。`Seven`、`Eight` 明写了覆盖、缺次及有限区间待证输入，依赖这些输入的结论仍为条件定理。本次仅重放冻结代码，没有推进六至八门精确值或跨预算推导。

## 旧核与后续工作的界线

- 本次按 P 中的 128 个核心模块与 18 个连接模块计数。R 的 `MatrixFormal` 还包含许多独立课题，不能从本报告推出整份旧工程已经移植。`MultiplicationGenericExact` 的共同开集、`MultiplicationFivefoldSlice` 的五重根切片、`MultiplicationMonomialRays` 的单项式射线，以及另一组 34 参数的通用秩见证不在这里的重放清单。后者的两个原始计算脚本另得到模 101 采样余数 66 和系数余数 53，未将该算术结果计入 Lean 证明。
- P 已覆盖两份 33 维目标闭盒、三种线路的开像和总输出层面的分类。指定表中更紧的边界与三次项常数、逐标签分类、指定系数子式的确切模值分别在后续 `Refinements`、`Histories`、`Minors` 中核对。它们不改变这份冻结输入的证明数和复验范围。
- Taylor 证书的 `eb`、`lb`、`rb` 已在 P 中按原始的三个整数逐行检查，位移分子 10178 是本次重新代入公式得到。闭盒中收缩和实解的存在给出了迭代近似的数学基础。这里未验收特定精度权值的计算程序、数值稳定性或实际矩阵求值软件。

## 洁净复现方法

在独立 WSL 目录导出 R、P，未使用其他工作树的项目产物。仅共享已缓存的工具链和固定依赖。下列是便于复验的低内存路线，`packages` 为包含锁定提交和构建缓存的绝对路径，`repo` 指向同时包含两个提交的仓库。需要提供 `flock` 命令。单进程复验可使用独立锁，与其他复验共用机器时可将 `lock` 指向约定的同一文件。

~~~bash
set -euo pipefail
R=084c682fdabdd61b3dacb44b6bfecb195a22f322
P=a5a198e1b220c489102b2731ae0338fdfc3c084d
work=$(mktemp -d)
lock=${lock:-"$work/replay.lock"}
mkdir "$work/old" "$work/new"
git -C "$repo" archive "$R" -- MatrixFormal MultiplicationBudget |
  tar xf - -C "$work/old"
git -C "$repo" archive "$P" -- Monograph/Legacy4371 Monograph/Lean/LocalConvexity.lean |
  tar xf - -C "$work/new"
export LEAN_NUM_THREADS=1 GIT_OPTIONAL_LOCKS=0
cd "$work/old/MultiplicationBudget"
for f in degree30 degree32/degree31_boundary degree32/cubic degree32/taylor_exp
do
  python3 -IB "$f/verify.py"
done
cd "$work/new/Monograph/Legacy4371"
python3 -B - "$work" "$packages" "$lock" <<'PY'
import sys
import verify
from Connections import check
work, packages, lock = sys.argv[1:]
verify.ENV["LEAN_NUM_THREADS"] = "1"
run = verify.run
def guarded(cwd, args, **kw):
    if args[:4] == ["lake", "env", "leanchecker", "-v"]:
        return "".join(run(cwd, ["flock", lock, *args[:4], mod], **kw)
                       for mod in args[4:])
    if args[0] == "leanchecker":
        args = ["flock", lock, *args]
    return run(cwd, args, **kw)
verify.run = guarded
sys.argv = ["verify.py", "--packages", packages, "--originals", work+"/old/MatrixFormal",
            "--build-dir", work+"/core", "--report", work+"/core.json"]
verify.main()
sys.argv = ["Connections/check.py", "--core-build", work+"/core",
            "--report", work+"/connections.json"]
check.main()
PY
~~~

上述命令为方便复验取整个 `MultiplicationBudget`。本次实跑只取相关原稿、程序、README 和证书。两个版本固定的脚本均未执行 `--record`。P 的 `verify.py` 内部把 `LEAN_NUM_THREADS` 固定为 2，单独设置外层环境变量不能覆盖该值。上面通过导入脚本调整进程内的环境字典，并把每次核心重放调用拆成单模块，仍由原验证逻辑汇总和比对。

实跑先按 P 的 `verify.py` 默认设置编译。核心编译和逐项公理检查已结束，按每批八个模块重放时前十一批返回成功，第十二批遇到内存不足，原进程中止。恢复时 WSL 服务也曾中断，未把中断当作任何模块通过的证据。复验沿用本次从空目录生成的核心对象，逐份校验 128 个源文件和配置，记录 384 份对象分件的 SHA-256。改用单线程并逐次加锁，在 `lake env` 提供的环境中逐个运行 `leanchecker -v`，先处理序号 89–128，再完整复跑 1–88。每份日志须返回零、没有诊断且恰好列出指定模块。另行直接重跑 `LegacyAxioms`，调用原 `sources`、`check_pins`、`inspect_output`，按原生成规则重建两个清单并和 P 的机器清单按 LF 字节比较。此流程没有将初次中断的整批指令报告为成功。

连接层调用 P 的 `Connections/check.py` 入口，传入上述只读核心。使用同一单线程设置，在锁内重放 `LocalConvexity` 和 `Connections`。连接模块全部重新拷入另一个空目录，编译输出只写入那个目录。

本文中的导入重放使用随 Lean 4.37.1 分发的 `leanchecker`。它在每个目标的导入环境中用同一内核重查新声明，包括可用的私有部分。本报告没有从空内核重放整个 mathlib，也没有使用第二套独立证明内核。独立性体现在审查者、输入提取、构建目录、重算过程和结论核对。

## 验收记录

- 用 Git 树对象逐文件核对 P 中 146 份 Lean 源文件、两个验证脚本以及三个工具链和依赖配置文件，核对 R 的原始文件与证书。核心 128 个模块由 120 个移植模块、6 个新增模块、根导出和核验入口组成。根导出可达其余 126 个数学模块。原具名证明 1027 条，另有 6 个新增模块的 44 条及 31 个精细行界，合计 1102 条。移植脚本对原证明头的核对是文本比较，允许 `affine_input` 的可见性变化和少数未用参数改名。我另对 120 个移植模块文本中的定义、归纳类型和变量等作规范化差异筛查，951 个片段只在五个文件发现变化。其中三个为严格导数证明的改写，一个将输入线性包标为不可计算，另一个为上述按因子次数去对称的剪枝。该文本核对不代替定理的语义核对。
- 核心的 127 条 Lake 编译记录均实际带 `--trust=0`，没有用预存项目产物代替。`LegacyAxioms.lean` 另以 `lake env lean --trust=0` 直接检查。干净构建后只导入 `Legacy4371`，临时编写 24 个外部 `example`，明确重述 $1,X$ 的初始线性包、同次与全输出的量词、立方体边界、三图及 Taylor 目标。全部通过 `--trust=0` 且无诊断。
- `LegacyAxioms` 与 `Connections.Audit` 作为核验程序本身也参与编译和重放。逐常量的计数针对其导入的本地数学模块，含私有证明和自动生成辅助声明。两边都把 `collectAxioms` 和逐项 `#print axioms` 对照。
- 连接层的 18 份文件逐份执行 `lean --trust=0 -o`，编译完成后另写 15 条外部 `example`，直接以 $1,X$ 的线性包、首项条件、相对闭包、有理系数恒等式、35 权重的实际导数、第二项渐近式等重述命题。15 条全部通过，诊断输出为空。连接层重放期间 18 份对象及其分件哈希保持不变。连接核验前后再比对核心的全部 384 份对象分件，均未改变。
- 单模块重放日志按 `replaying` 逐条核对。核心 128 份、连接层 18 份全部返回成功，日志中没有额外项目模块、重复或缺失。两个清单的 `replayed` 合并后按完整模块名升序、每名一个 LF，SHA-256 为 `dcd0cbe06261a4b78bfc480682a70ea76060241a86d667658089af744c774ef4`。146 份源码审核、编译和导入重放均未发现警告、缺证或非标准公理依赖。
- 逐项复查的计数按模块和声明名联合索引。核心 4086 条常量记录中有 4074 个不同名称，10 个名称各有两条，1 个名称有三条。对应 `Degree30.padd` 附近的七组自动辅助定理、`Cubic32.chart.eq_1`、`Degree30.etaRaw.eq_1` 和 `Degree30.target.eq_1`。为消除仅按名称取最后一项的风险，我又从各导入模块的 `ConstantInfo` 逐条取这 23 份声明的直接引用并对公理取并集，和本模块原记录逐项相同。12 次同名比较中类型全部相同，10 对证明项相同。余下 `padd.eq_def` 和 `padd.eq_2` 的证明项统一私有辅助前缀 `MultiplicationThirtyRel` 与 `Degree30Membership` 后也相同。此为审查比较，没有改动任何编译对象。连接层 456 项名称彼此不同，与核心也无重名。

|范围|模块数|源码具名证明|定理常量记录|逐项公理结果|外部重述|
|---|---:|---:|---:|---:|---:|
|核心|128|1102|2865|4086|24|
|连接|18|124|334|456|15|
|总计|146|1226|3199|4542|39|

所有公理结果均为 `propext`、`Classical.choice`、`Quot.sound` 的子集，其中 401 条无公理。计数包含前述重名自动项。按名称去重后共 4530 个常量名，其中 3187 个为定理。具名证明计数包括源码中的私有引理，不能当作公开定理数量。

复生成的四份机器清单和 P 冻结文件按 LF 字节相同。

|文件|SHA-256|
|---|---|
|核心 `AUDIT.json`|`5b6e4fc8b182ed4b970b6568aefeae8a5ea7a50f28c3a9eb2ab0e1c4036d3e89`|
|核心 `DECLARATIONS.tsv`|`5981c9a724f4b166f6ab49f2ba4e25a8bdb5903d51ec0e08596c50d3901556bb`|
|连接 `AUDIT.json`|`639af36f1ac2ea48a9362e19420bbe88b1cea016d13d68b6ef98a21756eca535`|
|连接 `DECLARATIONS.tsv`|`d2d5e02a7963d1de92fb57a1c8ce187fbf4af8777ee9deb1f8306fe6454e5b6b`|

**审查结论。** 在上述限定的 R 原稿结论与 P 代码范围内，模型、量词和证明目标相符，算术重算、独立构建、公理复核与导入重放通过。原稿的同次可达性、全输出闭包、泛型开像和条件判据须按各自的定义分别引用。这里没有从三图存在实开像推出联合稠密性，也未把后续证书、全书其余章节或未决命题计入通过范围。
