# 第十章共享读出式 (1)、式 (2) 和最优方向分布

原稿采用固定提交 `084c682fdabdd61b3dacb44b6bfecb195a22f322` 的 `StructureCompetition/SHARED-READOUT.md`，Git 对象 `daf784b6b17df3a07918b902fdfd24c1c4cf887a`。本说明续接 `SHARED_READOUT.zh.md` 中的初始四模块。全部 25 个模块可从 `StructureCompetition.SharedReadout.Norms` 导入。

**主要结果**　对所有满足原稿 §1 两个几何条件的有限维实内积空间，`two_dimensional` 给出式 (1)。再要求每个允许空间都含共同空间 $V$，`universal_limit` 和 `universal_distribution` 给出式 (2) 和最优角度的概率测度弱收敛。后两个定理已去掉半代数、分段连续乃至几乎处处连续的假设。下文给出不依赖这些正则性条件的证明。

## 量词与闭包

设 $V\le W\le E$，$\dim W=\dim V+2$。给定实际读出空间的集合 $\mathcal A$，`extendsThrough` 表示对每个 $x\in W$ 有某个 $S\in\mathcal A$ 同时包含 $V$ 和 $x$。它允许 $\mathcal A$ 中还存在大量不含 $V$ 的空间。此时 $w_*=0$。若 $\delta=w_1>0$，任意正整数 $k$ 都有

$$
 0<\delta\sin(\pi/(2k))\le w_k\le\sin(\pi/(2k)).
$$

- `Frame` 和 `Upper` 给出 $L=V^\perp\cap W$ 的正交标准基、单位方向的半圆参数化和等距的 $k$ 个方向。任何单位目标的 $L$ 分量是某方向的带符号倍数，倍数绝对值至多一。用实际空间实现每个网格方向就得到上界。下界已在 `Lower` 验证。
- `Grass` 用正交投影算子的闭包定义 `grass`，证明极限仍为正交投影。投影算子相距小于一时两边的投影限制均为单射，故维数相同。`grass_iff_same_rank` 从而得到逐秩取闭包的原意。
- `Optimize` 的 `width_grass` 和 `adaptive_grass` 证明读出误差在此闭包下不变。闭包中有最优元组，实际集合中有任意近似的元组。任意非空 $\mathcal A$ 和 $k>0$ 都满足 `width_zero_iff`，即 $w_k=0$ 当且仅当存在 $S\in\operatorname{grass}(\mathcal A)$ 使 $W\le S$。这条判据不要求二维商空间。
- 式 (2) 使用的 `SharedFamily` 要求所有 $S\in\mathcal A$ 满足 $V\le S$。`restrictedFamily` 在原族内先加此条件，再对结果取闭包。若原族已有逐目标实现和正的单空间宽度，这两点在限制后仍成立。下文 $\delta$ 指限制后族的单空间宽度。

## 角密度和首项下界

在选定的正交标准基下记方向为 $u(t)$，记 $\sigma(S)=\|(I-P_S)|_L\|$。对每个 $S$，`Spectrum` 允许任意选取 $[0,\pi]$ 内的一处最小距离角 $c$。以 $u(c)+r u'(c)$ 检验最小性得到两个残差向量正交，从而

$$
 \operatorname{dist}(u(t),S)^2=m^2\cos^2(t-c)+\sigma(S)^2\sin^2(t-c).
$$

`incidence` 还给出 $u(c)\in S$ 时 $\sigma(S)=\operatorname{dist}(u'(c),S)$。`Density` 对闭包中的精确入射条件取最小值 $a(t)$，证明实现性、周期 $\pi$ 和 $\delta\le a(t)\le1$。`Envelope` 使用

$$
 g_n(t)=\inf_{S\in\operatorname{grass}(\mathcal A)}
  \left(\sigma(S)+n\operatorname{dist}(u(t),S)\right).
$$

这些函数连续，从下方单调趋于 $a(t)$。紧性保证对应极限，故 $a$ 可测且在每个有限区间可积。`Mass`、`Approximation` 给出累计积分的连续性、覆盖长度不等式及带权积分收敛。

`LocalMass` 与 `WeightedCover` 对每个非负连续测试函数 $\psi$、固定 $n$ 和 $0<e\le\pi/2$，在所有充分小的元组误差 $\eta$ 下证明

$$
 \int_e^{\pi-e}g_n(t)\psi(t)\,dt
 \le 2 k\eta \left(k^{-1}\sum_{i=1}^k\psi(c_i)+e\right).
$$

具体地，一个空间覆盖 $t$ 时有 $\sigma|\sin(t-c)|\le\eta$ 且 $g_n(t)\le\sigma+n\eta$。限制 $t\in[e,\pi-e]$ 排除了相隔 $\pi$ 的端点。在紧集上令 $\eta$ 降至零，必有 $t=c$。结合 $\operatorname{sinc}$ 的连续性，累计 $g_n\psi$ 质量在 $t,c$ 之间的差的绝对值至多 $\eta(\psi(c)+e)$。把这些实区间的长度相加即可。此处无需各空间覆盖的角区间互不相交。`Limit` 中的 `leading_lower` 对常测试函数应用该不等式，得到 $\liminf k w_k\ge J/2$，其中 $J=\int_0^\pi a(t)\,dt$。

## 去掉连续性条件的上界

`LeadingUpper`、`Limit`、`Distribution`、`Weak` 保留原稿只需有限处不连续的结论，并将其放宽到几乎处处连续。后一条路线先取 Lipschitz 上界，再按累计积分放置中心。以下 `Quantiles`、`Inflation`、`MeasurableMesh`、`Universal` 的证明完全去掉该附加条件。

固定 $0<\theta\le1$，定义
$$
 G=g_n+\frac{a-g_n}{\theta^2\delta}.
$$
有 $G\ge g_n\ge\delta$，固定 $\theta$ 时 $\int_0^\pi G\to J$。将 $[0,\pi]$ 分成 $k$ 个等 $G$ 质量区间，记每段质量为 $h$、长度为 $w$，故 $w\le h/\delta$。固定 $n$ 并令 $k$ 充分大，各段上 $g_n$ 的振幅都不超过 $\theta\delta$。

1. 若该段正中长度为 $\theta w$ 的闭区间内有 $c$ 满足 $a(c)\le g_n(c)+\theta\delta$，则全段上 $a(c)\le(1+2\theta)G(t)$。又有 $|t-c|\le(1+\theta)w/2$，从而 $a(c)|t-c|\le(1+2\theta)(1+\theta)h/2$。
2. 否则，中心区间上处处有 $G\ge1/\theta$，于是 $h\ge w$。直接取几何中点 $c$，利用 $a(c)\le1$ 得到 $a(c)|t-c|\le h/2$。

使用精确入射的最小空间，总误差以上述各段界为限。先取充分小的 $\theta$，再取充分大的 $n$，最后让 $k$ 增长。`universal_limit` 因而得到 $\lim k w_k=J/2$。

## 最优列表、换基与范数

`optimal_iff` 表明元组误差除以 $w_k$ 趋于一，等价于误差乘以 $k$ 趋于 $J/2$。`actual_optimal_exists` 在实际族中构造达到这一渐近条件的序列。对任意这样的序列及任意逐项选取的最近角，带权覆盖给出非负连续测试函数的下极限。对加常数后的正负两种测试函数再应用该结果，就得到有界连续测试函数的极限。`actual_distribution` 与 `universal_distribution` 分别处理原族和闭包，结论均是实直线上 `ProbabilityMeasure` 的弱收敛

$$
  k^{-1}\sum_{i=1}^k\delta_{c_i}\ \Longrightarrow\
  J^{-1} a(t)\,\mathbf 1_{(0,\pi]}(t)\,dt.
$$

重复选择按重数计算。最近角可选两端点，极限没有端点原子。$k=0$ 时的占位概率只用于把序列写成全体自然数上的函数。`Transport` 对两个正交标准基给出方向相同或相反时的密度相等，并由 `frame_invariant` 得到所有连续偶函数在实际单位方向上的积分相等。

`Norms` 用任意 `RealNorm` 同时测量单位目标和逼近误差。若 $c\|x\|\le N(x)\le C\|x\|$ 且 $c,C>0$，则 $(c/C)w_k\le w_k(N)\le(C/c)w_k$。`normWidth_ambient` 对通常的欧氏范数恢复原定义。`normWidth_pos` 证明一切有限列表的正误差。`reciprocal_order` 在式 (1) 的前提下给出正的常数夹界 $a_0/k\le w_k(N)\le b_0/k$。这里没有声称一般范数也有相同的精确首项常数。

## 作者复验

Lean 4.37.1 提交 `6be762c4573d467cf3159beda61a8e74cc269a36`，mathlib `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`，依赖锁 SHA-256 为 `73f3652fd83cfbc77796adecb06d33d43b0cde2ef36cb9beff2ea9d7515b59c4`。核对依赖提交和跟踪文件状态。依次处理以下模块，目录均为 `StructureCompetition/SharedReadout/`。

`Angles Zone Model Lower Frame Upper Grass Optimize Spectrum Density Envelope Mass Approximation LeadingUpper LocalMass WeightedCover Limit Distribution Weak Quantiles Inflation MeasurableMesh Universal Transport Norms`

25 份源码共 3165 行。对每份记录小写 SHA-256、两个空格、从 `StructureCompetition/` 开始的源码相对路径和 LF，按路径升序连接所得清单的 SHA-256 为 `4ee3f42ff4e23aae4da7d253dd7c903b1f8c6c2dacb15d159e99751254d52529`。

- 单线程逐源 `lean --trust=0 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false` 全部无警告。单导入 `StructureCompetition.SharedReadout.Norms` 后逐项打印 201 个公开具名证明的公理。
- 另用 `import all` 检查 433 个不同的模块常量，含 354 条定理常量和 217 条源码具名证明。每项 `collectAxioms` 与 `#print axioms` 对照一致，均属于 `propext`、`Classical.choice`、`Quot.sound` 的子集。源码具名证明逐一核对模块与行号。
- 各模块分别运行 `leanchecker -v`，按日志核对精确模块名，25 项导入重放全部通过。复验前后的 25 份源码指纹相同。

这些检查由证明作者实施。独立数学审查与独立复现另记。上述结论覆盖原稿一般几何和读出误差，不含不等宽球带定理、半代数投影的独立证明、§3 特定四十四次多项式的构造及共享障碍、§4 各预算嵌套例的建立。式 (2) 和分布结论已无需半代数投影结果。
