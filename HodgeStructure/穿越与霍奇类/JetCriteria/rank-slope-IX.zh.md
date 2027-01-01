# 只查一根厚椭圆曲线上的一个截面数

沿 [VI–VII](./rank-slope-VI.zh.md)。把参数行列式的消失阶换成原丛在**一个点、一份线丛**处的数。仍设 $[F_1]=d$ 于约化整 $K_0(X\times E)$。对每个闭点 $x\in X$ 与任意零度线丛 $L$，记
$$
  h_m(x,L)=\dim_\mathbb C H^0(E_m,F|_{\{x\}\times E_m}\otimes L^{-1}).
$$
这是有限复维数，不要求截面模在 $A_m$ 上自由。

**工作手证。** 对 $d\ge2$，有
$$
 \boxed{\quad D_j(F)\notin A^p_\mathbb C(X)
        \quad\Longrightarrow\quad
           h_m(x,L)+dj\ge m+1\quad\text{对每一对 }(x,L).\quad}          \tag{1}
$$
完全不要求任何一根椭圆纤维半稳定。等价地，如果 $h_m(x,L)+dj\le m$ 只在一对上发生，便能取回代数方向。$d=1$ 时 $D_j(F)$ 恒为代数方向，此时无需任何数值条件。

## 一　实际检验

由归一化相对 Fourier–Mukai 核，VI 的两项等秩矩阵 $D$ 限在 $(x,L)$ 为计算这根厚椭圆曲线上同调的矩阵，可能有统一平移。经过 $A_m$ 上左右可逆变换，其初等因子为 $t^{a_i}$，$0\le a_i\le m$，$a_i=m$ 即零。故
$$
                h_m(x,L)=\sum_i a_i,\qquad
                \operatorname{ord}_t\det D(x,L)
                                =\min\{m,h_m(x,L)\}.
$$

核与余核长度相同，因此所用导出次数不影响公式。由于 VI 的行列式首项来自 $\widehat E$，每个 $x$ 都在同一批有限例外 $L$ 之外达到全局消失阶 $s$。若 $\theta=0$，则所有点的截面数至少为 $m$。统一写为
$$
               \boxed{\quad s=\min_{L\in\operatorname{Pic}^0(E)}
                         \min\{m,h_m(x,L)\}\quad\text{对每一个 }x.\quad}             \tag{2}
$$

若有 $h_m(x,L)+dj\le m$，则 $s+dj\le m$，且 $d\ge2$ 时 $j<m-s$。由 VI–VII 即证 (1)。若 $d=1$，由 $[F_1]=1$ 取行列式知 $F_1\simeq\mathcal O$。沿 $t$ 幂零理想的对数，一份线丛变形由
$H^1(X\times E,\mathcal O)\otimes t A_m$
给出，故是从 $X$ 与 $E$ 的两份变形的外积。其 $D_j$ 为零，因为 $p>0$ 且沿 $X$ 的陈特征在变形中恒定。

还可将 (1) 写成延拓时间。若 $h_1(x,L)=q>0$，则正的 $a_i$ 恰有 $q$ 份。非代数读数使其中某一份至少达到
$$
                      \left\lceil\frac{m-dj+1}{q}\right\rceil .
$$
在这个值为正时，任取相应的初等因子，单位基截面在这许多层仍处于核中，约化不为零。所以不存在这样的长延拓时，读数必代数。

## 二　代价的两条不同增长律

给定 $y\in V$，其中 $V$ 是主册 W1331 的绝对允许空间。固定任意 $x$，允许所有满足 $[F_1]=d$、$D_1(F)=y$ 的实际丛及任意秩，置
$$
               c_m(y)=\min_{F,L}\{d+\min(m,h_m(x,L))\}.
$$
由 (2) 它与 $x$ 无关。有
$$
 \begin{aligned}
      y\in A^p_\mathbb C(X)
       &\ \Longrightarrow\quad \sup_{m\ge2} c_m(y)<\infty,\\
      y\notin A^p_\mathbb C(X)
       &\ \Longrightarrow\quad m+1\le c_m(y)\le m+2b+2.
 \end{aligned}                                                        \tag{3}
$$
第一行由 IV 对代数表逐项取直和，闭层沿 $E$ 平凡，取非平凡 $L$ 即得 $h_m=0$。$y$ 本身贝蒂有理时，秩 $2b+1$ 即已足够。

第二行下界由 (1)。上界要统一控制任意 $m$，而不是只取 VIII 的一份任意大秩表示。先用 W1331、1334 构造目标首项除以一枚固定非零整数 $c$ 的实际丛，从其整类扣掉约化常值项，所得 $\beta$ 在闭层为零，首项不变。取整系数 $a_i$，$1\le i\le p+1$，使
$$
       \sum_i a_i i^k=0\ (1\le k\le p),\qquad
       c=\sum_i a_i i^{p+1}\ne0 .
$$
由 Vandermonde 可选，先定系数再作上述除法。

取 $\xi=\sum_i a_i\psi^i\beta$。在普通第 $k$ 陈特征上 $\psi^i$ 乘 $i^k$，可在相对旗丛分裂后逐条线丛核对，或用主册的 Adams 权重再投到普通形式。于是低次陈特征全零，指定项正好为 $y$。用 [formal-I 第三节](./formal-I.zh.md) 对 $X\times E$ 的 $b+1$ 维底作统一秩下降，得整类 $2b+2+[H]\xi$ 的实际丛，高扭 $H$ 不改变该项。闭层整类为秩。计入截断的截面数至多 $m$，给出 (3)。

在 formal-III 的一维有理符号情形，可将极小化集合改成满足完整等式 $[F]=d+z_m$ 的所有表示，$D_1(z_m)\ne0$。该线代数时 $c_m\le2b+1$，若非代数则 $m+1\le c_m\le m+2b+2$。例如 $S^{21}$ 给出 $85$ 与 $[m+1,m+86]$ 两种可能。只要在 $m\ge86$ 的任一份秩 $86$ 表示上，一个点、一份线丛有 $h_m\le m-86$，就可取回整条有理线。反方向的难题是如何排除在所有足够小秩表示里每一条扭转都保留大量截面。截断是明确采用的费用定义，未声称未经截断也有同一上界。
