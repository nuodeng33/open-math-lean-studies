# 不用一般位置或维数计数，直接选择全部酉矩阵

[上一页](./moving-weil.md)第三节的结论还有一条独立证明。以下恰用到有限维复线性空间、复数域中的小扰动与矩阵恒等式。几何应用中，需要联立选择各个嵌入上的酉变换，本页只需在每处作**单侧**酉变换。上半部分也说明何处可以取等。

## 一　定理

令 $I$ 为有限集，$n\ge1$，取任意复线性子空间 $U\subseteq\prod_{i\in I}M_n(\mathbb C)$。对所有 $J\subseteq I$ 假设
$$
                   \dim\operatorname{pr}_J U\ge |J|(n-1)^2.
$$
则可以给每个 $i$ 选一枚固定的酉矩阵 $G_i$，使任一组矩阵 $X$ 都有
$$
               X_i=u_i+G_i S_i,\qquad u\in U,\qquad S_i^\top=S_i .
$$
矩阵 $S_i$ 用普通转置，酉条件用共轭转置。若只有一块且 $n\ge2$，把维数要求降低一会失败，即使每一侧都允许使用任意可逆复矩阵也如此。

## 二　让一批支持条件同时达到稳定点

按全体矩阵元的双线性配对取 $R=U^\perp$，令 $R_J$ 为支撑在 $J$ 中的部分。则 $\dim R_J\le |J|(2n-1)$。对分块酉阵 $g$ 令
$$
        F_g(x)_i=g_i x_i+(g_i x_i)^\top .
$$
选取 $g$ 使所有 $F_g|_{R_J}$ 的秩的和最大。秩和取非负整数且有界，故能取得。下面证明
$$
      x\in R_J,\quad F_g x=0\quad\Longrightarrow\quad
      F_h(gx)\in F_g(R_J)\quad\text{对每一组矩阵 }h .              \tag{1}
$$

若某线性映射 $f$ 在 $x$ 上为零，且 $d x$ 不在 $\operatorname{im}f$，则 $f+t d$ 在所有充分小且非零的复 $t$ 上秩严格增大。确实，加上常列 $d x$ 后在零处秩严格增大。有限多列独立在附近不消失，故对小 $t$ 保留下界。而 $t\ne0$ 时不必真加列，因为 $d x=(f+t d)(x/t)$。

先取 $h$ 仅在某块为 $vv^*$，其余为零。设 $c=v^*v$，$t=2\mathrm i s/(1-\mathrm i c s)$，其中 $s$ 是充分小的非零实数。则 $\bar t+t+\bar t t c=0$，所以 $(1+t h)g$ 仍酉。若这一 $h$ 违反 (1)，用 $f=F_g|_{R_J}$、$d=F_{hg}|_{R_J}$，则 $J$ 上的秩严格增加。所有其它限制的秩也不会降低，违背选取。最后所有这样的 $h$ 在复数上张满全矩阵空间。令 $P(v)=vv^*$，恒等式
$$
  2vw^*=P(v+w)-P(v)-P(w)
      +\mathrm i\,[P(v+\mathrm i w)-P(v)-P(w)]
$$
与逐行展开足够。线性性给出 (1)。

## 三　一块非零便要占用至少 $2n-1$ 个方向

若 $0\ne x\in R$ 且 $F_g x=0$，令 $J$ 为它的精确支撑。因 $g$ 可逆，$M=g x$ 在每个 $i\in J$ 都有非零斜对称块。任一这样的块记作 $M_i$，选枢轴 $a,b$ 满足 $(M_i)_{ab}\ne0$。令 $h_i$ 只在第 $a,b$ 列有自由向量 $u,v$。则
$$
    h_iM_i+(h_iM_i)^\top=0,\quad v_b=0
                               \quad\Longrightarrow\quad u=v=0 .
$$
先看两个对角项得 $v_a=u_b=0$，再看与第 $b$ 列对应的各项得 $u=0$，最后看第 $a$ 列得 $v=0$。故该块的线性像维数至少 $2n-1$。独立放入 $J$ 的所有块，(1) 强迫
$$
               |J|(2n-1)\le\dim F_g(R_J)<\dim R_J ,
$$
与假设矛盾。中间不等式严格，因为非零 $x$ 是核向量。

于是 $F_g$ 在整个 $R$ 上单射。前述双线性配对下，其转置恰为 $y\mapsto g^\top(y+y^\top)$。从 $U$ 和此转置的像取和，零化子为零，故覆盖全空间。取 $G=g^\top$ 也是酉阵。

## 四　少一维的反例

单块取 $U$ 为最前两行全零的矩阵空间，维数 $n(n-2)$。设 $g,h$ 可逆，若 $X=u+g S h$，则 $X h^{-1}g^\top$ 的前两行等于对称矩阵 $g S g^\top$ 的前两行。这迫使其 $12,21$ 元相同。取 $X=E_{12}g^{-\top}h$ 即不可能。

## 五　Lean 入口

- [MovingRank](./MovingSource/MovingRank.lean)和[MovingPeak](./MovingSource/MovingPeak.lean)从线性无关的开性推出秩的严格变化和联合最优点。
- [MovingCircle](./MovingSource/MovingCircle.lean)、[MovingSelf](./MovingSource/MovingSelf.lean)、[MovingRays](./MovingSource/MovingRays.lean)与[MovingUnitary](./MovingSource/MovingUnitary.lean)使每步扰动确实留在酉群中，并由全部单块的一维外积得到 (1)。
- [MovingPair](./MovingSource/MovingPair.lean)、[MovingSpread](./MovingSource/MovingSpread.lean)、[MovingAvoid](./MovingSource/MovingAvoid.lean)完成支撑的下界和整组避开。
- [MovingDual](./MovingSource/MovingDual.lean)、[MovingRestrict](./MovingSource/MovingRestrict.lean)、[MovingMeet](./MovingSource/MovingMeet.lean)中的 transverse 以所有投影秩为假设，直接给酉阵、其双向逆及共同分解。
- [MovingOne](./MovingSource/MovingOne.lean)的 single_transverse 给单块正面结论，[MovingCounter](./MovingSource/MovingCounter.lean)的 sharp 给任意两侧可逆矩阵的反例。

这一包只形式化复线性代数定理，未形式化上一页把它用于周期和代数循环的几何构造。
