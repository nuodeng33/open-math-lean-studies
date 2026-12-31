# 在约化完全交的任意单个分量上识别周期

设 $m=n+1,\ n\ge1$，用 $x_1,\dots,x_m,y_1,\dots,y_m$ 作 $S$ 的线性坐标。令 $Z=V(Q_1,\dots,Q_m)\subset\mathbb P^{2m-1}$ 是约化完全交，$a_i=\deg Q_i$，$\delta=\sum(a_i-1)$，$s=m(d-2)$。设 $X=V(F)$ 光滑，$g_i=\partial_{x_i}F$ 在 $Z$ 上没有公共零点。记
$$
  b=\det(\partial_{x_i}Q_j),\qquad
  \tau:(S/(Q,g))_{s+\delta}\longrightarrow\mathbb C
$$
为任意非零顶次泛函，例如固定次序的 Grothendieck 留数。

**结论。** 对每个不可约分量 $Z_j$，存在唯一的 $b_j\in(S/(Q))_\delta$，在该分量上等于 $b$，在其余分量上为零。若 $Z_j\subset X$，则
$$
         \int_{Z_j}\mathrm{Res}_X\frac{P\Omega}{F^m}
                          = c\,\tau(b_jP),\qquad P\in S_s,            \tag{1}
$$
其中 $c\ne0$ 只与固定坐标、方程、迹和积分的规范有关。$Z_j$ 自身不必完全交、Cohen–Macaulay 或正规。其余分量无需位于 $X$ 上。如果 $\ell$ 逐分量等于常数乘 $b$ 且在未包含于 $X$ 的分量上为零，$\tau(\ell\,\cdot)$ 因而在被包含分量的周期泛函张成内。

## 1　把分量上的常规形式送到整个完全交

取 $Z_j$ 的一份光滑射影解消，复合到 $Z$ 记为 $f_j:T_j\to Z$。$T_j,Z$ 都是 $n$ 维 Gorenstein 概形。由[适当态射的对偶迹](https://stacks.math.columbia.edu/tag/0B6X)有
$$
 R f_{j*}\omega_{T_j}[n]\longrightarrow\omega_Z[n],\qquad
 f_{j*}\omega_{T_j}\longrightarrow\omega_Z.
$$
第二箭头是第一箭头在最低次数的上同调。迹与开限制、线丛扭转及到点的迹相容。这只在光滑的 $T_j$ 和完全交的 $Z$ 上使用对偶层。没有把 $\omega_{Z_j}$ 替换成光滑微分形式。

令 $\Omega$ 是普通射影体积形式，$\Omega_y=\iota_{E_y}(dy_1\wedge\cdots\wedge dy_m)$。后者是 $\mathbb P^{2m-1}$ 上的全局 $(m-1)$ 形式，带 $\mathcal O(m)$ 扭转。即使全部 $y_i=0$ 也无极点。取 $\Omega_y$ 在 $T_j$ 的拉回并经上式取迹，得到
$$
 H^0(Z,\omega_Z(m))=H^0(Z,\mathcal O_Z(\delta))=(S/(Q))_\delta.
$$
最后的等号用正维完全交的算术 Cohen–Macaulay 性。在各分量稠密的互不相交的光滑开片，迹在第 $j$ 片就是恒等，在其他片为零。由余法伴随同构，$\Omega_y$ 在第 $j$ 片对应 $\pm b$。直接在锥上计算
$$
 dQ_1\wedge\cdots\wedge dQ_m\wedge dy_1\wedge\cdots\wedge dy_m
 =\pm b\,dx_1\wedge\cdots\wedge dx_m\wedge dy_1\wedge\cdots\wedge dy_m,
$$
再收缩 Euler 场，模 $Q$ 后 $dQ_i(E)=a_i Q_i=0$，恰给此同构。吸收固定符号即得 $b_j$。由于 $Z$ 约化，稠密开上的这些取值决定整份截面。特别这里的逐分量延伸无需先证明 $b$ 在交集的消失阶。

## 2　顶次泛函就是 Čech 的取迹

记 $e=d-1$，则 $\omega_Z=\mathcal O_Z(\delta-m)$，$\omega_Z(me)=\mathcal O_Z(s+\delta)$。在 $g_1,\dots,g_m$ 给出的无基点覆盖上，
$$
  A\longmapsto\operatorname{tr}_Z
              \left[\frac{A}{g_1\cdots g_m}\right]\quad(A\in S_{s+\delta})
                                                                    \tag{2}
$$
与 $\tau$ 相差一个非零常数。事实上 $g$ 的无基点 Koszul 复形扭到最后项 $\omega_Z(me)$，第一项为 $\omega_Z$。其中 $\omega_Z(ke)$ 对 $k=1,\ldots,m$ 的正次上同调全为零，因完全交的中间消失及对偶顶次 $H^0(Z,\mathcal O_Z(-ke))^\vee=0$。连续连接同态给
$$
 (S/(Q,g))_{s+\delta}\simeq H^n(Z,\omega_Z).
$$
在 $g_i\ne0$ 上用除以 $g_i$ 的 Koszul 局部同伦，连接同态即上述 Čech 分式，差固定符号。$Z$ 为正维完全交，$H^0(Z,\mathcal O_Z)=\mathbb C$，故右侧迹非零，(2) 得证。

## 3　回到 $X$ 上的留数

对 $Z_j\subset X$，由 [Carlson–Griffiths 的 Jacobian 覆盖公式，见 Villaflor Loyola §4，PDF 第 7 页](https://arxiv.org/pdf/1812.03964#page=7)，$P\Omega/F^m$ 的留数的 $(n,n)$ 分量拉到 $T_j$ 后，在 $g_i\ne0$ 的逆像覆盖上由
$$
                  \frac{\pm P\Omega_y}{n!\,g_1\cdots g_m}
$$
代表。这里 $m$ 个坐标方向的收缩把 $\Omega$ 变成 $\pm\Omega_y$。这 $m$ 份开集无需覆盖整个 $X$，在 $T_j$ 上覆盖即可。也不假设它们在解消上仿射，Čech 类自然映到层上同调。

上式分子来自 $f_{j*}\omega_{T_j}(me)$ 的全局截面。先在 $Z$ 上用这个推前层写 Čech 分式，再经 $f_{j*}\omega_{T_j}\to Rf_{j*}\omega_{T_j}$，得到的正是解消上的类。由第 1 节的迹及适当复合的迹相容性，它在 $T_j$ 的积分是 $Z$ 上 $P b_j/(g_1\cdots g_m)$ 的迹乘固定非零规范。第 2 节遂给 (1)。解消基本循环推到 $X$ 为 $[Z_j]$，因为映射在该分量上一般次数一。环境修正对本原留数配对为零。最后若给定原类及各分量均为有理类，留数完备性给复线性张成后可用有理线性方程回到有理张成。

上述论证独立于如何先得到 $\ell$ 的分量比例。未证明任意 $\ell$ 都有此性质。
