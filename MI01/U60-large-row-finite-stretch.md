# U60：大行方向的无参数有限伸缩下界，$3<q<4$

**范围。** 经典，未 Lean。承接 [U59](U59-continuous-row-Hermite.md) 的 (10)，并使用 [R10](R10-continuous-upper-wy.md)。严格上界全局极值在 $K=q-1,\ p=2q/K,\ 3<q<4$ 时，按 U59 同比归一使 $H$ 的谱为 $1,t$，$0<t<1$。如 $H_{11}\ge H_{22}$，则**任意** $c>0$ 有
$$
 \boxed{\quad F(1+c)>qc^2\Delta\max\left(1-(1+c)\varepsilon,\frac1{2(1+c)}\right),
 \qquad \varepsilon=\frac{e(1-e)(e+13)}{60(1+e)},\quad e=q-3.\quad}       \tag{1}
$$
这里 $F(x)=\Gamma_H(x)-\Gamma_{A/\gamma}(x)$，$\Delta=\mathcal C(A)-\mathcal C(H)>0$，各记号见 U59。特别地，若严格两列极值的大行方向匹配点为 $x=1+c$，置 $l=H_{22},\ v_*=(H^K)_{22},\ \rho=H_{12}^2/(H_{11}l)$，必有
$$
        c<21/20,\qquad
 c^2(1-(1+c)\varepsilon)<(1-\rho)^K l^K/v_* .                        \tag{2}
$$
注意 (1) 非任意输入的不等式，(2) 尚未与失配条件全域对撞，尤其失配指向小行时另需处理。

## 1. 令 U59 的 $e_0$ 为零

置 $\omega\in[1/2,1)$，$\nu_*=\omega\delta_1+(1-\omega)\delta_t$，$h=m_1(\nu_*)$，$f=m_2(\nu_*)=h(1+t)-t$，$u_*=m_K(\nu_*)$。沿用 U59 的 $g_b,\alpha,k,\psi$ 和 $d\mu(v)=\sin(\pi e)v^e\,dv/\pi$。以下 $E$ 为正测度
$$
      d\eta(v)=\frac{v^2}{(v+t)^2(v+1)^2}\,d\mu(v)
$$
归一为概率后的期望。记合流差商
$$
    j_0=[t,t,1] X^K,\qquad k_0=[t,t,1,1] X^K=\int d\eta>0,\qquad
    U=1+j_0/k_0 .
$$
差商公式由 $X^K=\int X^3/(X+v)\,d\mu(v)/v$ 得。$j_0\ge1,\ k_0\le e$，因为 $X^K$ 二阶导递增、三阶导递减，Hermite–Genocchi 积分允许把 $t$ 单调降至零；相应差商 $[0,0,1]X^K=1,\ [0,0,1,1]X^K=e$。

选取
$$
 T=1+c\,\frac{E[(U+v)\alpha(v)R(v)]}{E[(U+v)\alpha(v)]},\qquad
 R(v)=\frac{v k(v)^2}{(1+c k(v))\alpha(v)},\qquad D=E\psi,
 \quad \psi=\alpha(T-1-cR).                                         \tag{3}
$$
带权积分均收敛，因为 $v\alpha(v)\le f$ 且 $0\le R\le1$。令 $\Pi=a+bz+d z^K+Tg_0(z)-g_c(z)$，$d=D-h(T-1)$，选唯一的 $a,b$ 使 $\Pi(t)=\Pi'(t)=0$。由 U59 (6)，除去仿射项，
$$
                \Pi(z)\equiv D z^K+\int\psi(v)\frac{z^2}{z+v}\,d\mu(v).
$$
故 $[t,t,1,1]\Pi=k_0(D-E\psi)=0$，$[t,t,1]\Pi=j_0D+k_0E[(1+v)\psi]=0$，这正给出 $1$ 点双零。再取四阶差商，对正 $z$ 有
$$
 \frac{\Pi(z)}{(z-t)^2(z-1)^2}=k_0 E\frac{\psi-D}{v+z}.                 \tag{4}
$$
同点取连续值。式 (4) 的右侧在 $z=0$ 亦收敛。

## 2. 符号与尺度

在大行条件下，$R$ 严格递增至 $h^2/f$。确实
$$
 R(v)=\frac{v(hv+t)^2}
  {(fv+ht)(v^2+(1+t+ch)v+(1+c)t)} .
$$
把导数乘以分母平方并除以 $hv+t$，得三次式，降幂系数为
$$
\begin{split}
 &c h^2 f+h^2(t^2+3t+1)-3ht(t+1)+2t^2,\\
 &t[c h(f+2h^2)+4h^2(t+1)-h(t^2+5t+1)+t(t+1)],\\
 &3h^2t^2(c+1),\qquad ht^3(c+1).
\end{split}
$$
前两式略去 $c$ 项后在 $h\ge(1+t)/2$ 均增，于左端分别为 $(1-t+4t^2-t^3+t^4)/4,\ t(t^3+2t^2+2t+1)/2$，皆正。故 $1<T\le1+c h^2/f\le1+c$。于是 $\psi$ 从正到负只过零一次，且为正时严格递减。又 $E[(U+v)\psi]=0$ 迫 $D=E\psi>0$（以变号点处常权相减）；所以 $\psi-D$ 亦从正到负只过零一次。因其均值为零，(4) 严格为正。这证得 U59 (4) 的非负要求，且无需 U59 (5) 的逐点 $\psi\ge0$。

有用的积分估计为
$$
 \frac{1-e}{8}\le E\alpha/h\le\frac{1-e}{2},\qquad
 0<\frac{D}{ch}\le\frac{h^2}{f}
       \min\left(\frac{1-e}{2},\frac{e}{1+e}\right).                  \tag{5}
$$
事实上 $\omega/(v+1)\le\alpha\le h/(v+1)$，$\omega/h\ge1/2$。$d\eta$ 概率化后随 $t$ 从零增至一按似然比右移（两个密度的比为正常数乘 $(v+t_1)^2/(v+t_2)^2$）。于是 $E(1+v)^{-1}$ 介于 $t=1$ 和 $0$ 的 Beta 积分值 $(1-e)/4$ 与 $(1-e)/2$。这可直接以 $y=1/(1+v)$ 换元核实。再用 $D\le(T-1)E\alpha$，以及
$D=-E(v\psi)/U\le c E(v^2 k^2)/U\le c h^2 e/(1+e)$，最后 $f\le h$，即得。

## 3. $D_1$ 的系数非负，且剩余质量足够

记 $M=m_q(\nu_*),\ N=1+t^q$，$L_H$ 仍指 U59 的伸缩余项。因 U59 (8) 在参考分布取零且 $e_0=0$，
$$
 \beta=1+D/h-T,\qquad
 \sigma h^q=L_H(c)-L_H(0)-(T-1)(L_H(0)-h u_*)-D u_* .               \tag{6}
$$
由 $X^K$ 的一阶差商夹在 $x^{K-1}+y^{K-1}$ 和 $K(x^{K-1}+y^{K-1})/2$ 之间（前者直接消分母，后者用 $X^{K-1}$ 凸），有
$$
        h u_*\le L_H(0)\le (K/2) h u_* .
$$
另有
$$
             L_H(c)-L_H(0)\ge \frac{K(K-1)}6 c h^2 m_{K-1}.           \tag{7}
$$
证明：写 $B=\operatorname{diag}(1,t),\ y=(\sqrt\omega,\sqrt{(1-\omega)t})^T$，$f_0(b)=\operatorname{tr}(B+b yy^*)^q$。由 U59 迹积分，$f_0^{(4)}(b)>0$，因为四阶微分只剩负对数秩一项 $6 k(v)^4/(1+b k(v))^4$ 乘正权，零端和无穷端皆可积。故 Taylor 至三阶给左侧至少 $c f_0'''(0)/(6q)$。记 $z_i=1,t$，有
$$
 f_0'''(0)/(2q)=\sum_{i,j,k} y_i^2 y_j^2 y_k^2 [z_i,z_j,z_k]X^K .
$$
此式由 $f_0'(b)=q y^*(B+b yy^*)^K y$ 的二阶展开得，例如在两正点外围共用闭围道上把 resolvent 展至二阶，留数就是合流差商。因 $X^e$ 凹，二阶差商的单纯形积分至少为 $K(K-1)(z_i^e+z_j^e+z_k^e)/6$，求和得 (7)。

为比较 (6) 中各项，用
$$
 \frac{f m_{K-1}}{h u_*}
   =1-\frac{\omega(1-\omega)t(1-t)(1-t^e)}{h u_*}
   \ge1-\frac{t(1-t)^2}{1+t}>\frac{22}{25}.
$$
此处 $u_*\ge\omega$ 且 $h\ge(1-\omega)(1+t)$；末式可用 $3(1+t)-25t(1-t)^2$ 在 $[0,1]$ 最小值 $85/27-68\sqrt{34}/135>0$。又
$$
 \frac{22 K(K-1)}{150}>
      \frac e2+\min\left(\frac{1-e}{2},\frac e{1+e}\right).
$$
在 $e=\sqrt2-1$ 直接为真，右侧往右恒为 $1/2$，往左导数至少 $1$ 大于左侧导数。用 (5)、(7) 代回 (6)，除以 $c h u_* h^2/f$，即得 $\sigma>0$。

所需剩余质量则直接由 (6) 给出：
$$
 \frac{\Gamma_H(1+c)}{qc^2}-\sigma h^q
      =\frac N{q c^2}+\frac M c+(1+D/h)h u_*+T(L_H(0)-h u_*)
       >h u_*\ge1/4\ge\Delta .                                       \tag{8}
$$
末步由 U56 §1 的逐列行列式估计 $\Delta\le(H^K)_{12}(\sqrt{hl}-H_{12})/2$（证明仅用接触正性，与 $K$ 无关），以及 $(H^K)_{12}\le1/2,\ h,l\le1$。

## 4. 曲率损失与匹配点

U59 (10) 中 $a_*/q\ge\tau\Delta$，其中 $1-\tau\le\varepsilon$。确实 U51 中 $\lambda=F'_T$ 由凸性最大于 $z\downarrow0$，且 $1-\tau=\lambda/2$。用该稿记号，双曲函数展开给
$$
 T/T(0)=1-(2+e)z^2/3+O(z^4),\quad
 F/F(0)=1-\left(\frac{7-3e^2}{60}+\frac{(3+e)^2}{12}\right)z^2+O(z^4),
$$
配合 $T(0)=(1+e)^2/(3+e)^2,\ F(0)=e(1-e^2)/(3(3+e)^2)$ 即得。显然 $\varepsilon<(1-e)/8$；亦有 $\varepsilon<1/24$，因为 $e(1-e)/(1+e)\le3-2\sqrt2$ 且 $14(3-2\sqrt2)<5/2$。

于是 $T\tau+\beta\ge1+D/h-T\varepsilon>1-(1+c)\varepsilon$。另一方面由 (3) 与 $h=\alpha+vk$，
$$
 T\tau+\beta\ge T(E\alpha/h-\varepsilon)
       + E\frac{v k}{h(1+c k)}
       \ge \frac{1-E\alpha/h}{1+c}\ge \frac1{2(1+c)} ,
$$
其中用 (5)。由 $\sigma>0$、$D_1\ge0$ 及 (8) 代 U59 (10)，以 $m_*+\zeta=1,\ \zeta>0$ 即得 (1)。

如有 U59 §4 的两列匹配点，三角测试给
$F(1+c)\le q\theta l^K\Delta/v_*$，其中
$\theta=((1+c)t)^K/(l^K(H_{1+c}^K)_{11})$，$H_x=\operatorname{diag}(\sqrt{x},1)H\operatorname{diag}(\sqrt{x},1)$。谱 Jensen 给 $(H_x^K)_{11}\ge x^K h^K$，故 $\theta\le(1-\rho)^K$，且 $l^K/v_*\le1$。由 (1) 得 (2) 的第二式。若 $21/20\le c\le3$，则 $c^2(1-(1+c)/24)>1$（单增，查左端），若 $c\ge3$ 则 $c^2/(2(1+c))>1$，均不可能。这就证明 (2)。
