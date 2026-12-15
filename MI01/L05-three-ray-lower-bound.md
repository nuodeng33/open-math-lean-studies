# L05：带符号三射线下界极值的统一违例上限

**范围。** 固定 $3/2<p<2$、有限的两个输出维度上限，任意有限块列数和相容列宽。记下界反例倍数的最大值为
$$
 M_p^-=\max_{T\ne0}\frac{\|C_p(T)\|_p}{\|T\|_p},
$$
限制至多两列时记为 $M_{p,2}^-$。定义
$$
 \alpha=\frac{2-p}{p}\in(0,1/3),\qquad
 A_\alpha=\frac{(1-2\alpha+4\alpha^2)(1-3\alpha)}{1-\alpha},\qquad D_\alpha=(1-\alpha^2)(1-14\alpha/5),\qquad 0<A_\alpha<D_\alpha<1.
$$
则
$$
 \boxed{\quad M_p^-\le \max\left\{M_{p,2}^-,\ (1-A_\alpha/(91D_\alpha))^{-1/2}\right\}.\quad} \tag{1}
$$
更精确地，若一个严格最坏点有三个线性无关的标量列外积，其反例倍数**严格**小于第二项，因而小于 $\sqrt{91/90}$。允许严格负梯度槽、原块为零、总 Gram 奇异，**不调用上界猜想或把带符号矩阵当成普通上界极值**。本结论仍允许小的严格违例，不是三转二或完整解。经典证明，未 Lean。

方法参考本目录 [U04](U04-three-column-curvature.md)、[U05](U05-cross-gap.md)、[U06](U06-three-ray-bound.md) 的高指数伸缩曲率与余项策略，以及 [Ma 的椭圆覆盖稿](https://doi.org/10.5281/zenodo.24859135) §§5–6 的相邻三射线重配。本稿给出下界独立参数、带符号的逆支撑与奇异支撑处理，不主张优先权。

## 1. 记号与支撑内的逆测试

设
$$
 s=p/2,\quad \kappa=\frac1{1-s},\quad l=\kappa-2>2,\quad t=l+1=\frac1\alpha,\quad
 q=\frac{p}{p-1}=\frac{2t}{l}.
$$
取未正则化严格最坏点。写 $T=[F_1\,\cdots\,F_N]$，$F_j=(T_{1j};T_{2j})$，$Q=TT^*$，$c_j=(\|T_{1j}\|_p,\|T_{2j}\|_p)^t$，$C=[c_1\,\cdots\,c_N]$，$S=CC^t$。删去零列。由 [L01](L01-positive-signed-span.md) §2 取 $\varepsilon=0$，最坏点存在，且 $S\succ0,\ S_{12}>0$。归一化为
$$
 \|S\|_s=1,\quad \|Q\|_s=\gamma<1,\qquad
 W=(Q/\gamma)^{1/\kappa},\quad H=S^{1/\kappa},\quad Z=W^\dagger .
$$
于是 $\operatorname{tr}W^t=\operatorname{tr}H^t=1,\ H_{12}>0$。记 $\mathcal H=\operatorname{ran} W$，$\dagger$ 表示支撑上取逆、支撑外取零。

对任意列 $F$ 的像含于 $\mathcal H$，$c=(\|F_1\|_p,\|F_2\|_p)^t$，追加 $\sqrt{\delta}F$ 并在 $\mathcal H$ 内求右导数，得
$$
 \operatorname{tr} ZFF^* \ge \gamma c^t H^{-1}c . \tag{2}
$$
因为极小比值对应 $\operatorname{tr}Q^s-\gamma^s\operatorname{tr}S^s\ge0$，而 $Z=\gamma^{1-s}Q^{s-1}$（支撑上）。各实际列求和两端相等，故逐列等号。

对任何测试列 $D$（无需像含于 $\mathcal H$），置 $d=(\|D_1\|_q,\|D_2\|_q)^t$。二次配方和块 Hölder 给
$$
 \operatorname{tr} WDD^*
 =\sup_{\operatorname{ran} F\subseteq\mathcal H}
    \big(2\operatorname{Re\,tr}D^*F-\operatorname{tr}ZFF^*\big)
 \le\sup_{c\in\mathbb R^2}\big(2d^tc-\gamma c^tH^{-1}c\big)
 =\gamma^{-1}d^t H d . \tag{3}
$$
第一项上确界由 $F=WD$ 实现。这只使用支撑内的下界变分，不要求 $Q$ 在全空间可逆。

## 2. 保留符号与定量交叉亏量

令
$$
 Y=ZT,\qquad J=\gamma H^{-1}C,\qquad R=H^l .
$$
关键恒等式为
$$
 WY=T,\qquad YY^*=\gamma W^l,\qquad JJ^t=\gamma^2 R. \tag{4}
$$
逐块可写 $Y_{ij}=J_{ij}U_{ij}$，其中 $\|U_{ij}\|_q\le1$ 且 $\operatorname{Re\,tr}U_{ij}^*T_{ij}=\|T_{ij}\|_p$。理由如下：

- 非零原块：取它的单位范数对偶支撑 $U_{ij}=\|T_{ij}\|_p^{1-p}(T_{ij}T_{ij}^*)^{s-1}T_{ij}$，负幂在支撑取值。对最坏点的原矩阵变量作实微分，得所述公式，包括 $J_{ij}=0$。即使 $Q$ 奇异，$p>1$ 时对 $\operatorname{tr}|T|^p$ 仍可微。
- 零原块：该列非零，$H^{-1}$ 非对角元严格负，故 $J_{ij}<0$。向该块作任意单侧扰动 $\delta\Delta$，由极小性有 $\operatorname{Re\,tr}Y_{ij}^*\Delta\ge J_{ij}\|\Delta\|_p$；故 $\|Y_{ij}\|_q\le -J_{ij}$，取 $U_{ij}=Y_{ij}/J_{ij}$。不需要让零槽的 $Y_{ij}$ 消失。

对每列记 $j_0=(J_{1j},J_{2j})^t$，定义实对称测试阵
$$
 (M_j)_{ab}=\operatorname{Re\,tr} U_{aj}^* W_{ab} U_{bj}\quad(a,b=1,2).
$$
由 (4) 得 $M_j j_0=c_j=\gamma^{-1}H j_0$。由 (3) 的纯行测试，$(M_j)_{aa}\le\gamma^{-1}H_{aa}$。因此 $\gamma^{-1}H-M_j$ 有非零核向量 $j_0$ 且迹非负，故必为
$$
 \gamma^{-1}H-M_j=\delta_j
   \binom{J_{2j}}{-J_{1j}}\begin{pmatrix}J_{2j}&-J_{1j}\end{pmatrix},
 \qquad \delta_j\ge0. \tag{5}
$$
此处绝不将 $J_{ij}$ 替换成绝对值。

还有 $\operatorname{tr}M_j R\le1$。事实上 $R$ 为二阶逐项非负正定阵，可用下三角 Cholesky 写 $R=\sum_a v_a v_a^t$，$v_a\ge0$。把各列 $(v_{a1}U_{1j};v_{a2}U_{2j})$ 横拼成 $T'$。其两行左 Gram 分别成比例，故 [G01](G01-common-row-gram.md) 在 $q>2$ 给 $\|T'\|_q\le\|C_q(T')\|_q\le\|R\|_{q/2}^{1/2}=1$：第二步只是在非负列阵左乘对角收缩。于是 $\operatorname{tr} M_j R=\operatorname{tr}W T'T'^*\le1$，因为 $q/2=t/(t-1)$。由 (5)
$$
 \delta_j\, j_0^t\operatorname{adj}(R)j_0\ge\gamma^{-1}-1 . \tag{6}
$$

令 $P$ 为相应空间中的第一行投影，$\mathcal C(D)=\operatorname{tr}P D(I-P)D^l$。由 (4)、(5) 及 Cauchy–Schwarz，
$$
 \begin{aligned}
 \mathcal C(W)-\mathcal C(H)
 &=\gamma^{-1}\sum_j \delta_j(J_{1j}J_{2j})^2\\
 &\ge\gamma^{-1}(\gamma^{-1}-1)
 \frac{(\sum_j J_{1j}J_{2j})^2}{\sum_j j_0^t\operatorname{adj}(R)j_0}
 = (1-\gamma)\frac{R_{12}^2}{2\det R}>0 . \tag{7}
 \end{aligned}
$$
即使某些 $J_{1j}J_{2j}<0$，平方和比较仍按**带符号的总和**使用。

## 3. 三射线的两条伸缩曲率

设实际列中有三条外积 $c_j c_j^t$ 线性无关。对 $D_z=\exp(zP/2)$ 定义 $g_b(A,z)=\operatorname{tr}(D_z A D_z)^b$，$W_z=D_z W D_z,\ H_z=D_z H D_z$。直接伸缩原表得
$$
 g_s(W^\kappa,z)\ge g_s(H^\kappa,z).
$$
另一方面对足够小 $|z|$，连续选取全正权 $u_j(z)$，$u_j(0)=1$，使
$$
 \sum_j u_j(z)c_jc_j^t=D_z^{-1}H_z^\kappa D_z^{-1}.
$$
只需固定其余权为一，对三条基射线解线性方程。令 $Q'_z=\sum_j u_j(z)D_z F_jF_j^* D_z$，则相应压缩 Gram 为 $H_z^\kappa$。由 (2) 的实际列接触和逆 Hölder，
$$
 \gamma\operatorname{tr} H_z^t
 =\operatorname{tr} W_z^\dagger Q'_z
 \ge \frac{\|Q'_z\|_s}{\|W_z\|_t}
 \ge \gamma \frac{\|H_z\|_t^\kappa}{\|W_z\|_t}.
$$
这里 $\operatorname{ran}Q'_z\subseteq\operatorname{ran}W_z$，逆 Hölder 只在此支撑上取，见 [L02](L02-one-dimensional-lower.md) §4。第一等号不假设伪逆与合同变换交换：令 $L=D_z W^{1/2}$，则 $L^*(LL^*)^\dagger L$ 是到 $\mathcal H$ 的正交投影，在 $F_j=W^{1/2}W^{\dagger/2}F_j$ 上代入即得迹配对。于是 $g_t(W,z)\ge g_t(H,z)$。

这两条不等式均在 $z=0$ 取等。记
$$
 L_b(x,y)=b(x^b+y^b)-(x+y)\frac{x^b-y^b}{x-y},\quad
 \mathcal D_b(A)=\sum_{x>y}\|E_x P E_y\|_2^2 L_b(x,y)
$$
其中 $E_x$ 为谱投影，$\|\cdot\|_2$ 为 Frobenius 范数。由 [U04 §2](U04-three-column-curvature.md)，
$$
 g_b'(A,0)=b\operatorname{tr}P A^b,\qquad
 g_b''(A,0)/b=b\operatorname{tr}P A^b-\mathcal D_b(A).
$$
对 $b=s<1$ 和奇异 $A$，沿本合同轨道秩不变，在零点附近正谱与零分离；可在零附近把幂函数光滑改为零，不改变轨道上的矩阵函数。由此同一差商公式仍成立，不在零谱处直接对 $x^s$ 求导。因此
$$
 \mathcal D_t(W)\le\mathcal D_t(H),\qquad
 \mathcal D_s(W^\kappa)\le\mathcal D_s(H^\kappa). \tag{8}
$$

## 4. 双曲函数的下界夹逼

令
$$
 U(\rho)=\frac{L_t(1,\rho)}{(1-\rho)(1-\rho^l)},\quad
 V(\rho)=\frac{-L_s(1,\rho^\kappa)}{(1-\rho)(1-\rho^l)},\quad
 a=\frac{2l^2-l+3}{l(l+2)(l-1)(l-2)},\quad
 b=\frac{(l+1)^2}{(l+2)(l-1)(l-2)} .
$$
对 $0\le\rho<1$，有 $aU(\rho)-V(\rho)\ge b$。在 $\rho=0$ 直接取等；在 $\rho=e^{-2x}\in(0,1)$，代入得
$$
 \begin{aligned}
 2U\sinh x\sinh(lx)&=l\cosh((l+1)x)-\frac{\sinh(lx)}{\sinh x},\\
 2V\sinh x\sinh(lx)&=\frac{\cosh((l+1)x)}{l+2}
    -\frac{\sinh x}{\sinh((l+2)x)} .
 \end{aligned}
$$
故 $(aU-V-b)4\sinh^2 x\sinh(lx)\sinh((l+2)x)$ 等于
$$
 E(x)=(b/2-a)\cosh(2(l+1)x)-(b/2)\cosh(2lx)
        +(b/2)\cosh(4x)+(1+a-b/2)\cosh(2x)-1 .
$$
令 $A=b/2-a=(l^2+3)/(2l(l+2)(l-1))$，$0<A<1$。$E$ 的常数项为零，且 $j\ge1$ 时 $(2x)^{2j}/(2j)!$ 系数为
$$
 A(l+1)^{2j}-(b/2)l^{2j}+(b/2)4^j+1-A .
$$
$j=1,2$ 时直接算得零。各权乘上自己的节点后，唯一的负权在节点 $l^2$，其绝对值与其余正权总和相同，且 $l^2$ 是其余节点的加权平均。对 $j\ge3$ 用严格凸函数 $z^{j-1}$ 得系数正，证毕。

对 $D=W,H$，$\mathcal C(D)=\sum_{x>y}\|E_x P E_y\|_2^2(x-y)(x^l-y^l)$。用这些非负权分别乘 $U(y/x)$ 和 $V(y/x)$，总和就是 $\mathcal D_t(D)$ 和 $-\mathcal D_s(D^\kappa)$。令 $\rho=\lambda_{\min}(H)/\lambda_{\max}(H)\in(0,1)$，由 (8)
$$
 b\mathcal C(W)\le a\mathcal D_t(W)+\mathcal D_s(W^\kappa)
 \le \mathcal C(H)(aU(\rho)-V(\rho)).
$$
联立 (7)，用 $R=H^l,\ \operatorname{tr}H^{l+1}=1$ 作二阶谱插值，
$$
 1-\gamma\le \frac{2\det R\,H_{12}}{R_{12}}\frac{aU(\rho)-V(\rho)-b}{b}
 =\frac{2\rho^l(1-\rho)}{(1+\rho^{l+1})(1-\rho^l)}
       \frac{aU(\rho)-V(\rho)-b}{b}. \tag{9}
$$

## 5. 消去谱比：统一的有理数余项

置 $y=(l+1)x$，$\alpha=1/(l+1)$。由上一节 $E$ 的公式，(9) 右端为
$$
 \frac{A_\alpha(\cosh(2y)-1)+B_\alpha(\cosh(2\alpha y)-1)
       +(\cosh(4\alpha y)-1)-(\cosh(2(1-\alpha)y)-1)}
 {8\sinh(\alpha y)\sinh^2((1-\alpha)y)\sinh((1+\alpha)y)\cosh y}, \tag{10}
$$
其中 $A_\alpha=2A/b,\ B_\alpha=2(1-A)/b>0$。分子中 $(2y)^{2j}/(2j)!$ 的系数
$c_j=A_\alpha+B_\alpha\alpha^{2j}+(2\alpha)^{2j}-(1-\alpha)^{2j}$ 在 $j=1,2$ 为零。对 $j\ge3$，用 $c_2=0$ 及 $2\alpha<1-\alpha$，有
$$
 0<c_j<A_\alpha[1-(1-\alpha)^{2j-4}]\le A_\alpha(2j-4)\alpha .
$$
分母中用 $\sinh(\alpha y)\ge\alpha y$ 和
$\sinh((1-\alpha)y)\sinh((1+\alpha)y)=\sinh^2 y-\sinh^2(\alpha y)\ge(1-\alpha^2)\sinh^2 y$，下界为
$$
 \alpha y(1-\alpha^2)\left[
 \sinh((4-\alpha)y)-\sinh((2+\alpha)y)-\sinh((2-\alpha)y)+\sinh(\alpha y)\right].
$$
对 $n=2j-1$，此下界的 $(2y)^{2j}/(2j)!$ 系数是 $\alpha j D_n$，其中
$$
 D_n=(1-\alpha^2)[(2-\alpha/2)^n-(1+\alpha/2)^n-(1-\alpha/2)^n+(\alpha/2)^n].
$$
$n=1$ 时为零。对 $n=3,5,7,9,11$ 用 Bernoulli 不等式和 $(1+\alpha/2)^n$ 在 $[0,1/3]$ 的凸弦上界，得到
$$
 \frac{D_n}{2^n-2}\ge (1-\alpha^2)
 \left(1-\alpha\frac{n2^n/4+3((7/6)^n-1)}{2^n-2}\right)
 \ge (1-\alpha^2)(1-14\alpha/5)> A_\alpha.
$$
中间是五个有理数比较；最后一式两边之差乘 $5(1-\alpha)$ 得
$\alpha(6-41\alpha+79\alpha^2-14\alpha^3)>0$，因括号内不小于 $6-41\alpha+(223/3)\alpha^2$，判别式为 $-103$。对奇数 $n\ge13$，
$$
 D_n\ge\tfrac89[(11/6)^n-(7/6)^n-1]>182 ,
$$
在 $n=13$ 直接算，随后右端递增。

对 $n\ge13$，$jD_n>182j>91D_\alpha(2j-4)$；前五项则有 $D_n\ge D_\alpha(2^n-2)$。因此分母减去分子的 $91D_\alpha/A_\alpha$ 倍，对 $z=(2y)^2$ 大于等于
$$
 \alpha D_\alpha \sum_{j=2}^6
 \frac{j(2^{2j-1}-2)-91(2j-4)}{(2j)!}z^j
 =\alpha D_\alpha z^2 P(z)>0,
$$
其中 $P(z)$ 的正性由 [U06 §2](U06-three-ray-bound.md) 的二次切线界给出：[有理数复核](check_l05.py) 同时独立检查这一步。故 $1-\gamma<A_\alpha/(91D_\alpha)<1/91$，相应原范数反例倍数是 $\gamma^{-1/2}$。若没有三个独立射线的最坏点，则由凹性消列可取至多两列。得 (1)。

**边界与审计更正。** 不可把本稿的 $D_\alpha$ 从归一化界中删去。早稿省略该因子而写成 $A_\alpha/91$，现撤回该推断；例如 $l=5,\ \alpha=1/6,\ e^x=5/4,\ \rho=16/25$ 时，(10) 减 $A_\alpha/91$ 为 $11376393748536621361858357999/30945439920691586674437620190195>0$。这是对标量估计的反界，不是原矩阵反例。以上不给出任意两列的统一上限；$1/91$ 很小也不是零。标量与积分计算不构成 Lean 证书。
