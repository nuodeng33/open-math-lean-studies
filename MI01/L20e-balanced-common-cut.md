# L20e：用同一切口消去两类势的三阶差商

采用 [L20a](L20a-half-power-row-shifts.md) 的严格下界全局极值、谱比 $\rho$、$t=\rho^{q/4},\ r=t^2$ 和较小的最大谱点权 $w$。本篇先处理
$$
 4\le q\le6,\quad d=2/q,\quad h=1-d,\quad n=2-d,\quad m=2+d,\quad
 \kappa=2m,\qquad
 0<t\le t_*:=7/320,\quad
 \frac r{1+r}\le w\le\frac12,\quad J=[w+(1-w)t^{2n}]^{1/n}\le t.
 \tag{1}
$$
在此域，$\mathcal W_{q/2}(W)\ge\mathcal W_{q/2}(H)$。与 L20a–d 拼接的**平衡权三射线**结论见 §4。经典推导及 [check_l20e.cpp](check_l20e.cpp) 仿射外包证书，未 Lean。

## 1. 同切口，分开验证

取长行。用 [L20c §1](L20c-complementary-paired-window.md) 的 $Z$ 与 [L20b §1](L20b-middle-pole-tangent.md) 长行的 $F$。记
$$
 j=\sqrt J,\quad M=j^{2n},\quad a=t/j,\quad B=a^{2n},\quad
 g=J/t,\quad S=g^{2h},\quad t=a^2 g,\quad j=ag ,
$$
$$
 Z(x)=Bx^d+(1-B)(1-M)x^n\frac{x^d-J^d}{x^n-J^n}.
$$
令 $c=7/10$, $T=t^\kappa$，并取
$$
 L^\kappa=\frac{T(1-c^\kappa)+w(1-T)}{1-c^\kappa+w c^\kappa(1-T)},
 \quad V=t/L^2,\quad k=t/L,\quad
 \xi=\frac{(c^{-2d}-c^4)(1-(ct)^\kappa)}
 {(1-L^\kappa)(1-k^\kappa)}.
$$
于是 $F(x)=\phi_L(x)+\xi k^4\phi_{ct}(x)$，其中
$\phi_i(x)=(x^m-i^{2d}x^2)/(x^m-i^{2m})$。这正是 L20b 的权，经 $1-L^\kappa$ 和 $L^\kappa-T$ 约分。

对任一变分 $f$ 置
$$
 G_f=\frac{f(1)-f(r)}{1-r},\qquad K_f=\frac{G_f-f'(1)}{1-r},\qquad
 q_f=\frac{2G_f-f'(1)-f'(r)}{(1-r)^2}.
$$
有 $q_Z<0$：直接用 [R12b §1](R12b-long-row-below.md) 的割线证明。该节这一部分只需 $0<d<1,\ n=2-d,\ J\le t$；明确地，$u>1$ 上相消后非负号来自 $(Ju+r)(Ju+1)-(J+ru)(J+u)=(J^2-r)(u^2-1)\le0$，而 $Bx^d$ 给严格号。下证 $q_F>0$。两变分均满足 $f'(r)>rf'(1)$，见 L20c §1。选择
$$
              f=q_F Z-q_Z F
$$
故 $q_f=0$、两权均正。用 [R12 (3)](R12-long-row-compact.md) 的代数恒等式，写 $z=\sqrt x$，$\ell=t$ 或 $1$，
$$
 \Gamma_{u,\ell}(z)=
 u(z^2)-u(\ell^2)-u'(\ell^2)(z^2-\ell^2)+K_u(z^2-\ell^2)^2,
 \quad u=F,Z .
$$
只需两项 $\Gamma$ 在**同一选择的** $\ell$ 下均非负。固定 $s=11/20$：
$$
       \ell=t \quad(0<z\le sL),\qquad
       \ell=1 \quad(z\ge sL).                                      \tag{2}
$$
$z=0$ 取连续性。必要时除以 $(z-\ell)^2$ 再连续延拓。单项的 $q_u$ 不为零，不能随意混用两个切点。

为分开计算两张三维图，先列参数界：
$$
  0<L\le.34,\quad 0<V\le.61,\quad 0<a\le.28,\quad 0<j\le.15,\quad
  k/a^2\ge1.21,\quad sL/j\ge.68 .                                 \tag{3}
$$
确实 $g\le1,\ M\le t^n,\ S\ge a^{2d}/(1+r)$，末式由 $M/r=a^{-2d}S$ 得。又 $1-c^\kappa>4/5$，故
$$
 L^\kappa\le T+M/(1-c^\kappa)\le t_*^{14/3}+5t_*^{3/2}/4<.34^5,\qquad
 V^m\le (1+r)t^d/(1-T)<.61^{5/2}.
$$
由 $a^{2n/h}\le t^2(1+r)^{1/h}$ 与 $2n/h\le6,\ 1/h\le2$ 得 $a\le.28$；$j\le\sqrt t$。还有
$$
 (L/g)^\kappa\le a^{4m}+\tfrac54 a^{2n}g^{-4d}
 \le .28^9+\tfrac54 a^{2n-4d^2/h}(1+r)^{2d/h}
 < 1.21^{-5},
$$
因为 $2n-4d^2/h\ge1,\ 2d/h\le2$。于是 $k/a^2=g/L\ge1.21$；最后 $sL/j\ge s/\sqrt V$。

## 2. 图 E0：伸缩势

写
$$
 H(i)=\frac{1-i^{2d}}{1-i^\kappa},\quad
 D(i)=\frac{d i^{2d}}{1-i^{2d}}-\frac{m i^\kappa}{1-i^\kappa}.
$$
$F(1)$ 的两项为 $H(L),\xi k^4 H(ct)$，其导数各再乘 $D(L),D(ct)$；$F(r)/r$ 的两项为 $V^2H(k),V^2\xi H(c)$，对应的 $F'(r)$ 各再乘 $2-D(k),D(c)$。先验
$$
 q_F>0,\qquad K_F>0,\qquad F(1)+(1-r)K_F-F(r)/r\ge0 .               \tag{4}
$$

**高段。** 在 $z\ge1/2$ 直接按 L20b §2 的双因子切线，把两个 $HP/Q$ 的和加上 $K_F(1+z)^2$，通分验非负。另在 $sL\le z\le1/2$，因
$$
  \frac{\phi_L(z^2)}{z^2}=
  \frac1{L^2}\frac{\sinh(d\log(z/L))}{\sinh(m\log(z/L))}
$$
随 $|\log(z/L)|$ 递减（$x\coth x$ 严增），下界取两端最小。验
$$
 s^2 H(s)\ge L^2[F'(1)+2K_F],\qquad
 4H(2L)\ge F'(1)+2K_F.
$$
故 $F(z^2)\ge z^2[F'(1)+2K_F]$。又 $F(1)-F'(1)-K_F=-r[F(1)+(1-r)K_F-F(r)/r]/(1-r)\le0$，给 $\Gamma_{F,1}\ge0$。

**低段。** 令 $y=t/z\ge k/s$。主极用 [L20d (1)](L20d-geometric-tangent.md) 的四次式 $Q_k,R_k$，仅把 $C_-$ 替为 $2\cos(\pi/m)$，$U_k$ 替为 $1-D(k)$；这是 L20b §2 低端的倒序式，正轴上 $Q_k>0$，不假设系数非负。副极按 L20b §2 取 $v=z/t$，将分子分母倒序为 $P_c^*(y),Q_c^*(y)$，其中分子已乘 $\xi H(c)$。舍去 $K_F$ 非负项，余项下界除 $V^2$ 后通分，只需
$$
          H(k)R_k Q_c^*+Q_k P_c^*\ \ge0\quad(y\ge k/s).
$$
将第 $i$ 次系数除 $k^{\max(2-i,0)}$。按 L20d (1)，常数及一次系数分别含 $k^4,k^2$，可无负幂地算出；平移 $y\mapsto y+k/s$ 用 Horner 传递，第 $i+1$ 项到第 $i$ 项在 $i<2$ 时乘 $1/s$，其余乘 $k/s$。验各项非负。

## 3. 图 E1：互补压缩

沿用 L20d (1)–(2) 的记号 $U=U(j), U_0=U(a), C=a^{2d}, f_1=(1-M)(1-C), E=(1-B)(1-j^{2d})$，现 $P=1/S$。有
$$
 f_*=Z(1)=B+E,\quad p_1=dB+(1-U)E,\quad F_*=S Z(r)/r=C+f_1,\quad
 I=K_Z-EU-hB=r\left[K_Z+\frac{f_*-F_*/S}{1-r}\right].
$$
置 $\epsilon=1.01a^{11/4}$。验
$$
  U_0 f_1-h C\ge0,\qquad EU>a^4/(1-r),\qquad EU\ge\epsilon j.
$$
因 $F_*\le1,\ r/S=a^4 g^{2d}\le a^4$，从 $K_Z$ 公式得 $K_Z>0$。于是
$$
 I/j\ge-\frac{a^3 g^{2d-1}}{1-r}
 \ge -\frac{a^{3-d(1-2d)/h}(1+r)^{(1-2d)/(2h)}}{1-r}
 \ge-\epsilon ,
$$
其中用了 $S\ge a^{2d}/(1+r)$ 及 $d(1-2d)/h\le1/4$。

**低段。** 如 L20d (2)，只需 $N(y)=f_1R_a(y)-hC Q_a(y)\ge0$。代 $y=a^2 X$ 除 $a^4$，由 (3) 有 $X\ge k/(sa^2)\ge11/5$。三、四次项根据 $U_0 f_1-hC\ge0$ 及 $Q_a$ 的非负系数可删，只验余下二次式。

**高段。** L20d (2) 给出的 $\Gamma_{Z,1}/(z-1)^2$ 下界是
$$
 E z^2 R_j(z)/Q_j(z)+ I(1+z)^2+hBz(2+z).
$$
舍末项，代 $z=jX$、乘 $Q_j(z)/j^4$。由 (3) 仅验
$$
 E X^2 \frac{R_j(jX)}{j^2}
      -\epsilon (1+jX)^2\frac{Q_j(jX)}{j^3}\ge0\qquad(X\ge .68).
$$
后一个分式系数为 $(\mu j,\nu,\pi_j/j,\nu,\mu j)$，$\pi_j/j=2\mu j-C_- A[1-B_*(1+J)]$。五、六次系数分别为 $j(\nu+2\mu)$、$j^2\mu$ 乘 $EU-\epsilon j$，可删。四次及以下平移验正。此法在 $j\downarrow0$ 时不需把两个无界积分互减，也保留 $d=1/2$ 的零系数。

## 4. 合并与重放

由 (2) 实际组合在长行给出 $q_f=0$ 且 $\Pi_{f,b}\ge0$ 对所有 $b>0$。按 [L18 §3](L18-paired-lower.md) 得半幂比较。**因此在 $4\le q\le6$、$w\ge r/(1+r)$ 的整个 $0<t<1$，不存在三条独立的标量列外积的严格下界全局最坏点。** 具体覆盖：

* $2/5\le t<1$ 用 L20a；$17/100\le t\le2/5$ 用 L20b。
* $7/320\le t\le17/100$ 用 L20c；$0<t\le7/320$ 用 L20d（$J\ge t$）和本篇（$J\le t$）。

全程从半幂到三分幂只用 L20a §3 的纯代数消元，两行及总质量配平由真实行伸缩给出。三条独立标量外积时 [L05 (7)–(8)](L05-three-ray-lower-bound.md) 和 [L19](L19-two-channel-support.md) 取 $a=q/3$ 严格相反。未将上界极值约束带入下界，未假设非负梯度。**本篇不排除 $w<r/(1+r)$ 或一般两列，未得到 $8/5<p\le12/7$ 的原题全区间，也不向 $q>6$ 作端点迁移。**

[check_l20e.cpp](check_l20e.cpp) 与 [check_r12.cpp](check_r12.cpp) 置同目录，按首行以 C++17、IEEE-754 binary64 最近舍入、启用断言、禁用 fast-math 和 FMA 融合。外包契约为 R12 §4、[π 澄清](R12-erratum.md) 与 R12a §4 的触零正幂端点法。E0 的坐标 $L\in(0,.34],V\in(0,.61],d\in[1/3,1/2]$，224 叶，最大深 10；E1 的坐标 $a\in(0,.28],j\in(0,.15],d\in[1/3,1/2]$，1235 叶，最大深 14。只在 $t>t_*$、或 E1 的 $j>a$ 或 $a^{2n/h}>t_*^2(1+t_*^2)^{1/h}$ 时剪枝。闭盒触零只用于外包正参数。
