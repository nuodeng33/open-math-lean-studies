# 四次曲率、两次度量改变与正有理极化

本包承接第 615 份第一节。直接使用第 614 份的四次表、九轴 Clifford 系统及 `KSMotion` 的标记变换。主要入口是 `KSFullPower.lean`。

**结论的边界**　任意正有理数 $d$ 和任意所给标记周期的有理极化已在矩阵层无条件构造。曲率误差公式、能量最小值的等号判据、四次张量的收缩与定向旋转保持度量也已证明。把它们接到真实联络仍有外部几何输入。`KSFull.Gauge.universal` 是带明示假设的传递定理。它没有证明第 613 份初始稳定丛存在，没有把 Kuga–Satake 阿贝尔簇上的霍奇类直接变成代数循环。

## 一　从表算出能量等号

记 $E(a)$ 为 Clifford 算子，$P(a)=E(a)\chi$，$J=E(x)E(y)$ 在余切向量上作用。若 $(x,y,a)$ 为有序正交单位三标架，置

$$
 B=P(a)^{-1}=\chi^{-1}E(a),\qquad G=BJ,\qquad G^{-1}=P(a)J^t .
$$

$G$ 是余切度量。`centerMetric` 验证给定中心恰为单位矩阵。`sameOrientation` 的正行列式条件配合三重 Clifford 乘积的交替化，推出同一有向正三平面归一化后具有同一 $G$。`faithfulOpen` 和 `metricOpen` 通过单位球面的紧性控制度量及其诱导的矩阵二次型，在中心和所需小变动下都严格正。

把每个实反对称曲率分量记作 $F$。约定

$$
\begin{aligned}
 Q(F)_{ijkl}&=F_{ij}F_{kl}-F_{ik}F_{jl}+F_{il}F_{jk},\\
 \operatorname{con}(T,B)_{ij}&=\sum_{k,l}T_{ijkl}B_{kl},\\
 q(T,B)&=-\operatorname{tr}(B\operatorname{con}(T,B)),\\
 E_G(F)&=\operatorname{tr}(GF^tGF).
\end{aligned}
$$

$Q$ 是外平方的一半，$E_G$ 采用全矩阵范数。`KSEnergy.Adapted.decomposition` 证明

$$
 q(Q(F),B)+2E_G(F)=\operatorname{tr}(BF)^2+E_G(F-JFJ^t).
$$

两项同时为零恰是 $(1,1)$ 型与零收缩。对实际系数表 $z$，`KSFull.flux` 与 `KSFull.chargeExact` 给出

$$
 \operatorname{con}(z,B)=256000P(a),\qquad q(z,B)=-8192000 .
$$

这里第一项由 $-5632(-46)-1536\cdot 2$ 得出。46 来自 32 维表示与九轴共同给出的 $32+2\cdot9-4$。这些数值依赖上述归一化，不含 Chern–Weil 公式的 $2\pi$ 等单位。

给定拓扑空间和对每个非空开集赋正测度的测度 $\mu$。每点 $t$ 的曲率分量指标集 $L_t$ 可以独立选取。假设四次表各坐标连续可积且

$$
 \int\sum_{i\in L_t}Q(F_{t,i})\,d\mu(t)=s z.
$$

`KSFull.bound` 给出总能量可积时的下界 $4096000s$。`KSFull.calibration` 证明所有点和分量均为原始 $(1,1)$ 型，当且仅当总能量密度连续可积且积分达到该值。由此也得 $s\ge0$，并且在等号解中 $s=0$ 当且仅当全部曲率分量为零。`KSEnergy.moveCriterion` 在更一般的积分表上证明了同度量换复结构时的充要条件，给定原来的等号解，只需两个收缩测量值相同。证明以积分零先得到几乎处处为零，再由连续性和测度全支撑推出逐点为零。不要求能在全空间连续选取一组纤维标架。

## 二　两步同时求解

`KSFull.Gauge` 使用的输入可在 `KSFullGauge.lean` 逐项查看。需要同一固定丛的联络族、在既定正交坐标下的实曲率分量、上面的固定积分表、一个作用于截面的算子环、Dolbeault 算子的平方由曲率 $(0,2)$ 分量完整读出、复规范变换作用为共轭、以及可被逐点评价分离的曲率收缩残差。实际联络的这些事实须另建模型核对。`antiPartZero` 由投影的实部和虚部公式推出型条件。`invariantType` 对共轭后的平方直接计算。

第一次更换法向的未知量为 $u$，第二次为 $v$。两条收缩方程合成一个 Banach 空间方程。`KSFull.Gauge.Analysis` 只在原点要求联合残差有严格 Fréchet 导数，并为其两个对角块提供 `KSElliptic.LinearData`。每块需一个与该块相差紧算子的参考同构、分部积分恒等式、非负梯度能量及没有非零平行去迹方向。`compactAlternative` 实际调用紧算子的 Fredholm 二择。`upperZero` 通过对常值限制求导得到右上块为零，左下块任意。`jointOpen` 用 Banach 隐函数定理同时给两步小解、趋于原点及局部唯一性。

`KSFull.Gauge.openPeriod` 将两次解和同一三平面内的旋转接合，得到含有起点的周期开部。`KSFull.Gauge.universal` 对每个正数 $\delta$ 选出一个合法倾角 $0<\varepsilon<\delta$。若该处有原高维环面的零斜率初始联络和上述分析输入，则对每个 $d>0$ 和每个所给周期，产生与之有理等价的可极化终点、曲率等号解及四次表的确切相似因子。原点假设没有包含可解邻域或终点存在性。

## 三　为什么有理正法向确实给出极化

`KSClifford.System.sandwich` 直接在切向量侧计算。令 $a$ 为当前正单位法向，$n$ 为垂直周期的任意法向，$d=(n,n)>0$，$H_n=P(n)J^t$，$U=E(n)E(a)$。则

$$
 2(a,n)H_n=UH_aU^t+dH_a .
$$

右边正定，所以 $P(n)$ 两个符号中必有一个可用。`KSFull.allPolar` 在不需要联络、分析数据或稳定丛的情况下，对所有 $d>0$ 和所有所给标记周期证明 $J^2=-1$ 并给出有理反对称矩阵 $P$，满足 $JP+PJ^t=0$ 和 $PJ^t$ 正定。矩阵关系保留在有理变换的两端。

## 四　尚未进入内核的部分

几何上仍需具体丛及其 Hermitian–Einstein 联络、平移坐标下 Chern–Weil 公式、上述参数化的算子与 Banach 空间、规范作用的可微性和线性化、移位椭圆同构与紧嵌入、分部积分、不可约性和光滑正则性。代数几何侧还要把可极化复环面与阿贝尔簇联系起来，完成 GAGA、陈类和等源图对应的比较。全部输入均反映为定理的适用范围，没有引入新公理。

## 回放

```text
python -B verify.py --packages /path/to/.lake/packages
```

使用同级目录 `../Nine`、`../KSFull`、`../KSSpectral`、`../KSMotion`，可通过 `--nine`、`--packet`、`--spectral`、`--motion` 指定。Lean 4.37.1 从空临时目录用 `--trust=0 -j1 -DwarningAsError=true` 依次重编 91 个本地模块，核验本包 144 项声明的公理与 120 条证明依赖路径，确认审计入口包含全部 91 个模块后用 `leanchecker --fresh KSFullEnergyAudit` 回放整个闭包。
