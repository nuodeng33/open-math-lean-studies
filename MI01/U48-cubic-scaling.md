# U48：接触点上整个行伸缩曲线的近三次下界

**范围。** 接 [R03](R03-contact-modular-bridge.md)，考虑高指数 $p\uparrow3$ 的严格全局极大值，$s=p/2,\ q=s/(s-1)\downarrow3$。只假设 R03 (1) 的固定非退化条件
$\operatorname{tr}S^s=1,\ \lambda_{\min}(S),S_{12}\ge\delta_0>0$，**不要求** $\mathcal D_q(A)\le\mathcal D_q(B)$，因此也允许一般两列。本文是 [Ma](https://doi.org/10.5281/zenodo.24859135) §6 (9) 一类下界在另一侧指数的渐近替代，经典推导，非 Lean。仍须有相反方向的三角测试及标量矛盾，本文单独不排除极值。

## 1. 结论

沿用 R03 的
$$
 A=(Q/\gamma)^{s-1},\quad B=S^{s-1},\quad
 Y=A^{q/2},\quad T=B^{q/2},\quad
 \Delta=\mathcal C(A)-\mathcal C(B)>0.
$$
取 $H=B,\ Z=A/\gamma,\ h=H_{11},\,l=H_{22},\,g=H_{12}$。令
$$
 m=\gamma^{-q},\quad \zeta=1-m,\quad
 D_1=h^q-\operatorname{tr}Z_{11}^q,\quad
 D_2=l^q-\operatorname{tr}Z_{22}^q .
$$
由 [G04](G04-global-extremal-pencils.md) 的两轴支撑 $D_i\ge0$，由 [U05](U05-cross-gap.md) (2) 和非退化条件 $\zeta=O(\Delta)$。设 $P$ 为第一行投影，记
$$
 \Gamma_R(x)=\operatorname{tr}\big(R^{1/2}(I+(x-1)P)R^{1/2}\big)^q,\quad
 F(x)=\Gamma_H(x)-\Gamma_Z(x).
$$
常数允许依赖 $\delta_0$，$o(\Delta)$ 在每个固定 $1\le x\le L<\infty$ 上一致，指除以 $\Delta$ 趋零，并不预设 $\Delta\to0$。有
$$
 0\le D_1+D_2\le3m\Delta+\zeta(h^3+l^3)+o(\Delta),                     \tag{1}
$$
$$
 F(x)\ge (x-1)^2(xD_1+D_2)+o(\Delta)
 \quad(1\le x\le2),                                                \tag{2}
$$
$$
 F(x)\ge 3m\Delta+\zeta(h^3+l^3)+o(\Delta)
 \quad(2\le x\le L).                                               \tag{3}
$$
另对所有 $1\le x\le L$ 都有 $F(x)\ge3m(x-1)^2\Delta+o(\Delta)$。可对调两行。

## 2. resolvent 的三阶余项

记 $K_R(u)=P R(R+uI)^{-1}P$ 在 $P$ 的像上，$u>0$。令
$$
 r_z(v)=zv-z^2v^2/2+z^3v^3/3-\log(1+zv).
$$
对 $3<q\le7/2$ 有 $t^q=c_q\int_0^\infty u^{q-1}r_1(t/u)\,du$，常数由 $t=1$ 决定，$c_q>0,\ c_q=O(q-3)$，后式由 $u\downarrow0$ 时的首项立即得出。于是 $\Gamma_R(1+z)$ 减去在 $z=0$ 的三次 Taylor 多项式恰为
$$
 c_q\int_0^\infty u^{q-1}\operatorname{tr}r_z(K_R(u))\,du\qquad (z\ge-1).        \tag{4}
$$
事实上 $\log\det$ 增量为 $\log\det(I+zK_R(u))$，其余各项为 $z$ 的至多三次式。严格地，先减去右式，则被积函数为至多三次式，可用四个固定 $z$ 值插值后积分；两侧积分均收敛（$z=-1$ 的零端至多另有对数）。右式在零附近是 $O_R(z^4)$，故剩下正是 Taylor 多项式。无需 $R$ 正定。

关键估计是
$$
 I_z:=\int_0^\infty u^{q-1}\operatorname{tr}\big[r_z(K_A(u))-r_z(K_B(u))\big]\,du
 =O(\Delta)\quad(0\le z\le L),
 \qquad I_{-1}\ge-O(\Delta).                                       \tag{5}
$$
注意端点**仅需下界**。

## 3. 用接触形状控制 (5)

由 R03 的 (5) 及 §4 三个微分的可逆性，可在行内变基、补零后写
$$
 Y_*=T\otimes Z_0,\qquad Z_0\succeq0,\quad\operatorname{tr}Z_0^2=1,\quad
 E=Y-Y_*,\quad \|E\|_2^2=O(\Delta),\quad
 N_{ij}=\operatorname{Re}\operatorname{tr}Z_0 E_{ij}=O(\Delta).
 \tag{6}
$$
这里 $2$ 表示 Hilbert–Schmidt 范数。R03 推至该处只用了接触、行质量及 $\mathcal C$ 差，并未用到 $\mathcal D_q$ 比较方向。令 $A_*=Y_*^{2/q}$，则将 (5) 中的 $B$ 换成 $A_*$ 不改变积分：沿 $Z_0$ 各谱线分别按比例代换 $u$，权恰为谱值平方。

以下写 $\beta=2/q,\ f(v)=v^\beta/(v^\beta+u),\ W=f(Y),\ W_*=f(Y_*)$，$K=PWP,\ K_*=PW_*P$。省略 $u$ 依赖。当 $0\le z\le L$，
$$
 0\le\operatorname{tr}[r_z(K)-r_z(K_*)-r'_z(K_*)(K-K_*)]
 \lesssim \|(K-K_*)K_*\|_2^2+\|(K-K_*)K\|_2^2 .                   \tag{7}
$$
这是将 $0\le r''_z(v)\lesssim v^2$ 的标量二阶余项按两谱基重叠模方求和。$z=-1$ 时 $r_z$ 在 $[0,1)$ 仍凸，保留左半即可。

由于 $T$ 谱在正紧区间，同一 $Z_0$ 谱线的两个 $W_*$ 谱值一致可比，零时同时为零。因此 $P W_*P=W_* L_u$，其中 $L_u$ 一致有界（先按各谱线取逆，零线取零）。于是
$$
 \|(K-K_*)K_*\|_2\lesssim\|(W-W_*)W_*\|_2,\quad
 \|(K-K_*)^2\|_2\le\|(W-W_*)^2\|_2
 \le\|(W-W_*)W\|_2+\|(W-W_*)W_*\|_2 .
$$
第一处不等号来自 $P$ 压缩，第二式首步用 Schatten 4 范数收缩。两个右端的平方积分均为 $O(\|E\|_2^2)$，因为在 $Y,Y_*$ 两谱基中只需
$$
 \int_0^\infty u^{q-1}(f(v)-f(w))^2(f(v)^2+f(w)^2)\,du
 \lesssim (v-w)^2 .
$$
按齐次令较大者为 1，较小者 $\le1/2$ 时用 $f(1)^4$，其余时由 $|f'(t)|\lesssim f(1)$（$1/2\le t\le1$）得到同一可积控制，常数在 $3\le q\le7/2$ 上一致。故 (7) 的二阶误差已控制。

## 4. 一阶切项

还须证对 $0\le z\le L$ 或 $z=-1$，
$$
 \left|\int_0^\infty u^{q-1}\operatorname{tr}r'_z(K_*)P(W-W_*)P\,du\right|
 \lesssim \Delta.                                                   \tag{8}
$$
取 $Z_0$ 的谱基。在谱线 $\lambda>0$ 上 $Y_*=\lambda T$，取 $T$ 的实正交谱基，记两个谱点 $v_i=\lambda t_i$，其中 $t_i$ 处于正紧区间；本节 $i,j$ 只在同一谱线上取值。压缩后的 $K_*$ 在该线上是标量，$r'_z(K_*)$ 模至多
$$
 C f(\lambda)^3(1+\lambda^\beta/u),
$$
因 $r'_z(v)=z^4v^3/(1+zv)$，且 $1-K_*\gtrsim1-f(\lambda)$。零谱线的切项为零。

将 $(W-W_*)_{ij}$ 的线性部分取为 $f[v_i,v_j]E_{ij}$，差商重合取导数。其余项在 $Y$ 的谱基 $e_k$（谱点 $y_k$）中为
$$
 \sum_k\langle i,e_k\rangle\langle e_k,j\rangle
    (y_k-v_i)(y_k-v_j) f[v_i,v_j,y_k].
$$
这是谱展开及一次插值的直接恒等式。对任意 $y\ge0$，
$$
 |f[v_i,v_j,y]|\lesssim f(\lambda)/\lambda^2 .
$$
确实 $y/\lambda$ 在含 $t_i,t_j$ 的稍大正紧区间内时用二阶导数界；在区间外用 $|f[v_i,v_j]|\lesssim f(\lambda)/\lambda$，以及
$f(y)\le \max(1,(y/\lambda)^\beta)f(\lambda)$，直接按插值误差除以两距离。故 Cauchy 将余项控制为 $C f(\lambda)\|E i\|\|E j\|/\lambda^2$。再用
$$
 \int_0^\infty u^{q-1} f(\lambda)^4(1+\lambda^\beta/u)\,du\lesssim\lambda^2
$$
并按谱线求和，贡献至多 $O(\|E\|_2^2)$。

对线性部分，换元 $u=\lambda^\beta v$，差商带 $1/\lambda$，积分权给 $\lambda^2$，其余各因子只依赖 $T,q,z,v$。上面的同一积分界保证系数一致有界；标量投影和谱基矩阵均实。故总线性项只通过 (6) 的实矩阵 $N$，贡献为 $O(\Delta)$。这证明 (8) 及 (5)。

## 5. 三次系数与端点的方向

先比较归一的 $B,A$。由行质量相同，$\Gamma_B(1+z)-\Gamma_A(1+z)$ 的常数项、一次项皆为零。把二、三次系数分别记为 $a,b$，交换两行后的相应系数为 $\bar a,\bar b$。由 [U04](U04-three-column-curvature.md) (1)（改用 $1+z$ 不影响差的二阶导数），及 R03 (7)，
$$
 a=\frac q2(\mathcal D_q(A)-\mathcal D_q(B))=3\Delta+o(\Delta).
$$
对两行交换，差变为原差以 $z\mapsto -z/(1+z)$ 代入后乘 $(1+z)^q$，故 $\bar a=a,\ b+\bar b=(q-2)a$。由 (4)、(5)，
$$
 \begin{aligned}
 \Gamma_B(x)-\Gamma_A(x)&=(x-1)^2(a+(x-1)b)+o(\Delta)\quad (1\le x\le L),\\
 D_2&\le m(a-b)+\zeta l^q+o(\Delta),\\
 D_1&\le m(a-\bar b)+\zeta h^q+o(\Delta)
     =mb+\zeta h^q+o(\Delta).
 \end{aligned}                                                     \tag{9}
$$
后两式分别取 $z=-1$ 及交换两行再取 $z=-1$，乘 $m$ 后补标量项。**没有**把 (5) 的端点单侧估计当等式。相加给出 (1)。

最后 $F(x)=m(\Gamma_B(x)-\Gamma_A(x))+\zeta\Gamma_B(x)$。因 $\zeta=O(\Delta)$，在乘 $\zeta$ 的项内可用三次幂代换 $q$，误差为 $o(\Delta)$。写
$$
 L_3(x)=x^3 h^3+l^3+3g^2 x(xh+l).
$$
由 (9) 中对 $D_1$ 的上界，得
$$
 F(x)\ge (x-1)^2\big[3m\Delta+(x-1)D_1\big]
             +\zeta\big[L_3(x)-(x-1)^3 h^3\big]+o(\Delta).           \tag{10}
$$
中括号 $L_3(x)-(x-1)^3h^3\ge h^3+l^3$，故 (3) 及第 1 节末的统一下界成立。再用 (1) 得
$$
 F(x)\ge (x-1)^2(xD_1+D_2)+
 \zeta\big[h^3 x(2x-1)+l^3 x(2-x)+3g^2x(xh+l)\big]+o(\Delta).
$$
在 $1\le x\le2$ 方括号非负，得 (2)。

注意 $m$ 一致离零（例如 $\gamma\le2$），但上述推导从未将 $m$ 换成 $1+o(1)$。这使下界在尚未证明 $\Delta\to0$ 或 $\gamma\to1$ 时也可使用。
