# L21：下界小谱失衡权的半幂，连续调极及同切口吸收

取 [L20a](L20a-half-power-row-shifts.md) 的严格下界全局最坏点，即 $q\in[4,6],\ p=2q/(q+1),\ W=(TT^*/\gamma)^{1/(q+1)},\ H=(C_p(T)C_p(T)^\top)^{1/(q+1)}$，两端同除以 $H$ 的原最大谱值，标量参考谱为 $1,\rho$。置
$$
 t=\rho^{q/4},\quad r=t^2,\quad d=2/q\in[1/3,1/2],\quad h=1-d,\quad
 n=2-d,\quad m=2+d,\quad \kappa=2m,\quad T_0=t^\kappa.
$$
$w$ 是两行在最大谱点的较小权。本篇证明
$$
   0<t\le1/200,\quad 0<w\le r/(1+r)
   \quad\Longrightarrow\quad
   \mathcal W_{q/2}(W)\ge\mathcal W_{q/2}(H).                         \tag{1}
$$
独立于块尺寸、列数和符号。其余权的小谱半幂见 [L20 总引](L20-index-balanced-three-rays.md)。**不是**失衡权的一般三分幂比较，亦不把下述纯势假设外推到两列曲率。证明为经典推导和 [check_l21.cpp](check_l21.cpp) 区间证书，未 Lean。

## 1. 长行的共同切口

用 [L20b §1](L20b-middle-pole-tangent.md)、[L20c §1](L20c-complementary-paired-window.md) 的真实矩阵势，变分 $F,Z$ 取在权 $1-w$ 的长行。记
$$
 \phi_i(x)=\frac{x^m-i^{2d}x^2}{x^m-i^{2m}},\qquad
 F=\phi_L+\xi k^4\phi_{ct},\qquad
 k=t/L,\quad V=t/L^2 .
$$
此处 $c$ 是副极参数，并非谱权比。记 $A=L^\kappa$，有
$$
 A=\frac{T_0(1-c^\kappa)+w(1-T_0)}
 {1-c^\kappa+w c^\kappa(1-T_0)},\qquad
 \xi=\frac{(c^{-2d}-c^4)(1-(ct)^\kappa)}{(1-A)(1-k^\kappa)} .
$$
同 [L20e](L20e-balanced-common-cut.md)，各变分或其非零非负组合 $f$ 有 $f'(r)>r f'(1)$。置
$$
 G_f=\frac{f(1)-f(r)}{1-r},\quad K_f=\frac{G_f-f'(1)}{1-r},\quad
 q_f=\frac{2G_f-f'(1)-f'(r)}{(1-r)^2},
$$
$$
 R_{f,\ell}(z)=
 \frac{f(z^2)-f(\ell^2)-f'(\ell^2)(z^2-\ell^2)}{(z-\ell)^2}.
$$
$R_{f,\ell}$ 在正节点连续合流。按 [R12 (3)](R12-long-row-compact.md)、[L18 §3](L18-paired-lower.md)，只需找到 $q_f=0$、满足
$$
 R_{f,\ell}(z)+K_f(z+\ell)^2\ge0,\qquad
 \ell=t\ (0<z\le sL),\quad\ell=1\ (z\ge sL),\quad s=11/20 .       \tag{2}
$$
此时同一 Hermite 余式在两段分别展开，与移位无关。零点用连续性。

## 2. 伸缩侧四张图

用有限小数表示有理数。计算域均附 $L^2V=t\le.005$；表中参数可独立变化。

图 | $L$ | $V$ | $c$ | 验证
---|---|---|---|---
A0 | $(0,.08]$ | $.80$ | $[.68,1]$ | $q_F>0$
A1 | $(0,.08]$ | $1.03$ | $[.68,1]$ | $q_F<0$
A2 | $(0,.08]$ | $[.80,1.03]$ | $[.68,1]$ | (3)，$e_0=e_2=0$
A3 | $(0,.16]$ | $(0,.74]$ | $.92$ | (3)，$e_0=.64,e_2=.18$，$0<q_F\le2.01$

所列 (3) 是
$$
 K_F>0,\qquad R_{F,1}(z)+K_F(1+z)^2\ge0\ (z\ge sL),\qquad
 R_{F,t}(z)\ge V^2[e_0+e_2(z/t)^2]\ (0<z\le sL).                 \tag{3}
$$

逐项给出验证。沿用 L20e §2 的 $H(i)=(1-i^{2d})/(1-i^\kappa)$ 及 $D(i)=d i^{2d}/(1-i^{2d})-m i^\kappa/(1-i^\kappa)$，L20b §3 处理 $c\to1$。有
$$
 f_0=\frac{F(r)}{rV^2}=H(k)+\xi H(c),\quad p_0=\frac{F'(r)}{V^2}=(2-D(k))H(k)+\xi D(c)H(c).
$$
$F(1),F'(1)$ 分别为两项 $H(L),\xi k^4 H(ct)$ 之和及各项再乘 $D(L),D(ct)$ 后之和，由此核 $K_F,q_F$。高段 $z\ge1/2$ 用 L20b §2 两个双因子下界通分平移。在 $sL\le z\le1/2$，$\phi_L(z^2)/z^2$ 随 $|\log(z/L)|$ 递减（L20e §2），核
$$
 s^2 H(s)\ge L^2(F'(1)+2K_F),\quad4H(2L)\ge F'(1)+2K_F,\quad
 F(1)+(1-r)K_F\ge V^2 f_0.
$$
最后一式等价于 $F(1)-F'(1)-K_F\le0$，故高段得证。

低段 $v=z/t\le5$ 仍用 L20b §2 在 $t$ 处的双因子下界。主极比 $k$ 且倒序，副极比 $c$ 不倒序；把 $R_{F,t}/V^2$ 的下界通分，减去 $e_0+e_2 v^2$，倒序平移 $1/5$ 核之。在 $v\ge5,\ z\le sL$ 直接用真函数
$$
  F(z^2)/(rV^2)\ge v^4 H(z/L)\ge v^4 H(s)
$$
（$H$ 递减，因 $D(i)>0$ 在 $0<i<1$）。验 $p_0>0$ 与
$H(s)>e_2+(e_0+p_0)/25+f_0/625$，即得
$v^4 H(s)-f_0-p_0(v^2-1)\ge(v-1)^2(e_0+e_2v^2)$。
这一改法保留了 $v^2$ 级的真增益，不需要让单节点的有理下界在相距很远的谱点仍是同阶。

若 $w\le.75\,t^m$，固定 $t,w,d$，令 $V$ 从 $.80$ 连续变到 $1.03$，取 $L=\sqrt{t/V}$ 以及
$$
        c^\kappa=\frac{A-T_0-w(1-T_0)}{A-T_0-w(1-T_0)A}.
$$
$L\le.08$，且 $c^\kappa<1$，分子除 $A$ 后至少 $1-(.005\cdot1.03)^{7/3}-.75\cdot1.03^{5/2}>.68^{14/3}$，故 $c\ge.68$。A0、A1 给中间值 $q_F=0$，A2 给 (2)。至此无需 $Z$。

## 3. 较大权 $w\ge.75\,t^m$ 时的压缩补偿

取 $c=.92$。置
$$
 M=w+(1-w)t^{2n}=j^{2n},\quad a=t/j,\quad
 g=j^2/t,\quad S=g^{2h},\quad B=a^{2n},\quad C=a^{2d},\qquad
 Z(x)=Bx^d+(1-B)(1-M)x^n\frac{x^d-j^{2d}}{x^n-j^{2n}} .
$$
由 $w\le r/(1+r)$，
$$
 g^n=M/t^n\le t^d(1+t^{2h})<.35^{5/3},\quad g\le.35,\quad j\le.042.
$$
由 $w\ge.75\,t^m$，
$$
 .75a^{4d}\le g^{2-3d},\quad
 a\le(4/3)^{1/3}t^{1/6}\le.46,\quad
 L^\kappa\le T_0+\frac{t^2}{1-.92^{14/3}}<.16^5,\quad
 V^m\le\frac{1-.92^5+t^2}{.75(1-T_0)}<.74^{5/2}.
$$
这里 $a^{2n}=t^{2n}/M$。故 A3 适用，$j\le sL$。另外
$$
 \frac{a^2}{V^2}\le
 B_*:=\left((at)^m+\frac{j^{2-3d}}{1-.92^\kappa}\right)^{2/m}<1,      \tag{4}
$$
因 $a^m L^\kappa/t^m\le (at)^m+a^m M/[t^m(1-c^\kappa)]$，且 $j^{2-3d}\le\sqrt{.042}$。

现在按 [L20d §1](L20d-geometric-tangent.md) 定义 $U=U(j), U_0=U(a), E=(1-B)(1-j^{2d}), f_1=(1-M)(1-C)$ 及其 (1) 的 $Q_y,R_y$；注意 $R_y$ 是多项式，非 (2) 的余式。相应公式为
$$
 f_*=Z(1)=B+E,\quad p_1=Z'(1)=dB+(1-U)E,\quad
 F_*=S Z(r)/r=C+f_1,\quad T_*=S Z'(r)=d C+(1+U_0)f_1.
$$
令 $\bar Q=-S q_Z$，图 A4 以
$$
 G_Z=(f_*-a^4 g^{2d}F_*)/(1-r),\quad
 \bar Q=[T_*+S(p_1-2G_Z)]/(1-r)^2
$$
核 $\bar Q>0,\ K_Z>0$。取 $f=\bar Q F+q_F S Z$，两权正且 $q_f=0$。

**高段。** 由 L20d (2)，
$$
 R_{Z,1}(z)+K_Z(1+z)^2\ge
 E z^2 R_j(z)/Q_j(z)+I(1+z)^2+hBz(2+z),
 \quad I=r\left[K_Z+\frac{f_*-F_*/S}{1-r}\right].
$$
$F_*\le1$，故
$$
 I/j\ge -a^3g^{2d-1}/(1-r)\ge-\epsilon_0,\qquad
 \epsilon_0=(9/8)a^{5/2}.
$$
用到了 $.75 a^{4d}\le g^{2-3d}$，以及 $(1-2d)/(2-3d)\le1/3,\ 4d(1-2d)/(2-3d)\le1/2$。同 L20e §3，把 $z=jX$ 代入，核 $EU\ge\epsilon_0 j$ 和
$$
 E X^2 R_j(jX)/j^2-\epsilon_0(1+jX)^2 Q_j(jX)/j^3\ge0\quad(X\ge1).
$$
五、六次项可按该式删去。因 $sL/j=s/\sqrt{Vg}\ge1$，高段即得 (2)。

**低段。** 写 $y=t/z$，$N=f_1R_a-h C Q_a$，则 $S R_{Z,t}\ge N(y)/Q_a(y)$。所以 A3 和 $K_F,K_Z>0$ 将问题化为
$$
 \bar Q V^2(.18+.64 y^2)Q_a(y)+q_F y^2 N(y)\ge0.
$$
置 $y=a^2X,\ \widehat Q=Q_a(a^2X)/a^4,\ \widehat N=N(a^2X)/a^4$。按 (4) 与 $q_F\le2.01$，当 $N<0$ 时只须验
$$
 \bar Q (.18+.64 a^4 X^2)\widehat Q(X)
      +2.01\,a^2 B_* X^2\widehat N(X)\ge0\qquad(X\ge0).             \tag{5}
$$
$N\ge0$ 时原式本已成立。设 $\mu,\nu,\pi_a$ 对应 L20d (1)，则
$\widehat Q=(\mu,\nu,\pi_a,\nu a^2,\mu a^4)$；
$\widehat N$ 的前三项是
$-[f_1(1+U_0)+hC]\mu,\ -[f_1(1+U_0)(2\mu a^2+\nu)+hC\nu],\ [y^2]N$
。三、四次分别为 $a^2[y^3]N,a^4[y^4]N$。
(5) 的常数非负，可删；若 $.64 a^4\bar Q+2.01a^2 B_*(U_0 f_1-h C)\ge0$，五、六次亦非负可删，因 $[y^3]N=(U_0 f_1-h C)\nu+2U_0 f_1\mu$。

在 $a\le.05$ 可改验 $\bar Q>.5,\ U_0f_1>hC$ 及 $\widehat N$ 的二阶截断在 $X\ge11/5$ 非负。这保证该段 $N\ge0$。在 $0<y\le(11/5)a^2$，由 $(1-y)^2R_a(y)=y^2-(1+U_0-U_0 y^2)Q_a(y)$、
$0<U_0\le h\le2/3,\ f_1+C\le1$ 得 $N/Q_a\ge-2$。而
$$
 .18\bar Q V^2>.09 a^2>2\cdot 2.01(11/5)^2 a^4,
$$
故无需在 $a\downarrow0$ 继续分盒。$U_0\le h$ 来自 $v/(e^{vL'}-1)$ 对 $v>0$ 递减，其中 $L'=-2\log a>0$。

## 4. 重放

[check_l21.cpp](check_l21.cpp) 与 [check_r12.cpp](check_r12.cpp) 同目录，依首行以 C++17、IEEE-754 binary64 最近舍入、启用断言、关闭 fast-math 与乘加融合重放。外包规则沿用 [R12 §4](R12-long-row-compact.md)、[π 说明](R12-erratum.md)、R12a §4 的触零正幂和 L20b §3 的 $c\to1$ 双曲级数。A0–A3 盒如表，A2 整体包络 $V\in[.80,1.03]$。A4 验 $a\in(0,.46],g\in(0,.35],d\in[1/3,1/2]$，只剪 $a^2g>.005,\ ag>.042,\ .75 a^{4d}>g^{2-3d}$ 的盒。A0–A4 叶数为 10、72、295、190、79998，最大深度 4、8、9、12、34。触零闭盒只用于外包正参数，不将 $t=0$ 作真实双节点。
