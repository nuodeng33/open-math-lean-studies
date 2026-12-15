# U41b：直接等号插值障碍也覆盖每个有限外端（含 $2$–$4$）

沿用 [U41](U41-strip-obstruction.md) 的对称表 $V$、$Z,w,\lambda,E,L,\theta=2/p$ 和中间映射 $F_\theta$。固定任意 $2<p<q<\infty$，置 $a=2/q$。对充分小的 $u>0$，不存在闭带 $a\le\operatorname{Re}z\le1$ 上有界连续、内点全纯的复线性映射族 $F_z$，两边界分别为 $\ell_q\to S_q$、$\ell_2\to S_2$ 收缩且保留指定中间映射。**仅排除此种证法，并非原题反例。**

反设沿 $u\downarrow0$ 存在这样的族，以下极限均沿该序列。写
$$
 A_{ij}(z)=E^T F_z(e_{ij})E,\qquad
 B_{ij}(z)=L^{-z/2}w_{ij}^{z/2} A_{ij}(z).
$$
如 U41，由 Hölder 和三线定理 $\operatorname{tr} L\sum B_{ij}(z)=1$。在左边界 $z=a+it$，
$\|L^{1/q}\sum B_{ij}(z)\|_q\le1$，其与 $L^{1-1/q}$ 的迹配对为一，所以由严格凸性 $\sum B_{ij}(z)=I$。

令 $w=w_{12}=w_{21}$，
$$
 C(z)=\frac{B_{12}(z)-B_{21}(z)}{\sqrt{2w}},\qquad
 J=\begin{pmatrix}0&-1\\1&0\end{pmatrix},\qquad
 g(z)=\tfrac12\operatorname{tr}J^* C(z).
$$
右边界 $\|L^{1/2}C\|_2\le1$，故 $|g|\le1+o(1)$，因为 $L\to I/2$。在中间点
$$
 C(\theta)=\frac{V_{12}}{\sqrt{2w}}L^{-1/p}J,\qquad
 g(\theta)\longrightarrow 1/\sqrt{p-1}.
$$

**左边界的椭圆。** 令 $x_{12}=1/\sqrt2,\ x_{21}=-1/\sqrt2,\ x_{11}=x_{22}=0$。对实 $\varepsilon$，左边界收缩给
$$
 \operatorname{tr}|L^{1/q}(I+i\varepsilon C)|^q
 \le\sum_{ij} w_{ij}\left|1+i\varepsilon x_{ij}/\sqrt{w_{ij}}\right|^q .
$$
两侧在零相等，右侧二次系数为 $q/2$。左侧二次系数作为 $C$ 的实二次型，随 $L\to I/2$ 收敛到
$$
 \frac q4\left[(q-1)\|\operatorname{Herm}(iC)\|_2^2+
                       \|\operatorname{Skew}(iC)\|_2^2\right].
$$
在 $I/2$ 处直接展开 $(I+i\varepsilon C)^*(I+i\varepsilon C)$ 即得，附近正定故二次型系数连续。极限二次型正定，故相对误差一致为 $o(1)$，与边界高度无关。将 $iC$ 沿实正交方向 $iJ,J$ 投影，分别属于 Hermitian、反 Hermitian 部分，得到
$$
 N(g)^2:=(q-1)(\operatorname{Re}g)^2+(\operatorname{Im}g)^2\le1+o(1).
$$

**解析矛盾。** 将每个 $g$ 乘以一个趋于一的正数，使右边界 $|g|<1$、左边界 $N(g)<1$ 均有一致严格余量（余量可依赖该序号）。令 $H(w)=2w^2/(1+w^2)$。单位圆盘内 $\operatorname{Re}H<1$；若另有 $N(w)\le1$，则 $\operatorname{Re}H(w)\le a$，且在 $|w|^2>a/(2-a)$ 时严格。事实上令 $r=|w|^2,\ x=\operatorname{Re}w$，有
$$
 1-\operatorname{Re}H(w)=\frac{1-r^2}{(1-r)^2+4x^2}.
$$
若 $r\le a/(2-a)$，用 $x^2\le r$ 即可；若 $r>a/(2-a)$，用 $2(1-a)x^2\le a(1-r)$ 给出严格性。

故带内有
$$
 |g|\le1,\qquad \operatorname{Re}H(g(z))\le\operatorname{Re}z,\qquad
 N(g(z))^2\le 1+(q-2)\frac{\operatorname{Re}z-a}{1-a}.
$$
分别用有界带最大值原理；第二式用 $H(g)$ 对每个序号有界，第三式用 $N(g)^2$ 次调和（亦可由各实线性投影的调和上界推出）。取紧开收敛子列，记极限为 $g_*$，因中间点值严格小于一，带内 $|g_*|<1$。又 $H(g_*(\theta))=\theta$，由第二式与最大值原理 $H(g_*(z))=z$，即 $g_*^2=z/(2-z)$。

现在令 $z\to a+i t$，取任一固定 $t\ne0$，沿子列使 $g_*(z)\to w$。第三式给 $N(w)\le1$，而
$$
 \frac a{2-a}<|w|^2=\left|\frac{a+i t}{2-a-i t}\right|<1,\qquad
 \operatorname{Re}H(w)=a ,
$$
与严格性矛盾。故证。
