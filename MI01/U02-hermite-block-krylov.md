# U02：严格支撑权重、有限步块 Krylov 生成与行维数障碍

**范围。** 这是 [G06](G06-common-kernel.md) 全局极大值的必要条件，非一般驻点的性质。仅经典证明；未 Lean，未作首创断言。它对较大的行给出维数上界，没有解决两侧均高维的 MI-01。

沿用 G06：在固定输出维数、允许任意有限列数和列宽的情形，$p=2s>2$，$\kappa=1/(s-1)=2/(p-2)$，$S=\sum_jv_jv_j^T$，$v_j=(a_j,b_j)^T$，$\|S\|_s=1$，$\|Q\|_s=\gamma$ 取全局最大值。只要行空间非空，标量示例给出 $\gamma\ge1$。删去零列及两行聚合公共零空间，必要时换行，令真实支持维数为 $1\le m\le n$，记
$$
Z=\begin{pmatrix}X&K\\K^*&Y\end{pmatrix}
=(Q/\gamma)^{1/\kappa},\qquad
H=\begin{pmatrix}d&k\\k&l\end{pmatrix}=\gamma S^{1/\kappa}.
$$

假设 $S\succ0$ 且至少一列混合。假想严格违例必满足这些条件：$S$ 秩一时将每列分解为列因子，先对各列右 Gram 用三角不等式再对列求和，得 $\|Q\|_s\le\operatorname{tr}S=\|S\|_s$；无混合列则 $Q$ 块对角，逐行三角不等式即得。空行亦已解决。此后只用 $X,Y\succ0$ 和 $Z\succeq0$，不假设整个 $Z$ 可逆。

**结论。** 令 $h=\lceil\kappa/2\rceil=\lceil1/(p-2)\rceil$。则
$$
\sum_{j:b_j>0}\frac{b_j^2}{\gamma(l+k a_j/b_j)^\kappa}
<\gamma^{-\kappa-1}\le1,\qquad
\operatorname{span}\{\operatorname{ran}Y^rK^*:0\le r<h\}=\mathbb C^n.
\tag{1}
$$
特别地 $n\le h m$。例如 $5/2\le p<3$ 时 $n\le2m$；$p\ge3$ 时 $n=m$。这约束的是极值的真实支持，**不能**推成任意给定 $n>hm$ 的未压缩输入已获证明；在该环境中最大值仍可能发生在较小支持上。

## 1. Hermite 严格权重界

这一段只依赖标量压缩表。$S\succ0$ 且 $S_{12}>0$ 保证 $H$ 的两谱值 $0<\alpha<\beta$ 不同且 $k>0$：由二阶矩阵函数的线性插值，非对角元乘的是严格正的一阶差商。$e_2$ 在两个特征方向上的分量都不为零，故 $\alpha<l<\beta$。

对 $b_j>0$ 记 $y_j=l+k a_j/b_j\ge l$。令 $\rho_{H,e_2}$ 为 $H$ 在第二坐标的谱测度，并比较两个正测度
$$
\nu=\sum_{b_j>0} b_j^2\delta_{y_j},\qquad
d\omega(x)=\gamma^{-\kappa}x^\kappa d\rho_{H,e_2}(x).
$$
由 $S=\gamma^{-\kappa}H^\kappa$，零、一、二阶矩分别为
$$
\begin{aligned}
\int 1\,d\nu&=S_{22}=\int 1\,d\omega,\\
\int x\,d\nu&=\sum_j b_j(Hv_j)_2=(HS)_{22}=\int x\,d\omega,\\
\int x^2d\nu&=\sum_{b_j>0}(Hv_j)_2^2
=(HSH)_{22}-k^2\sum_{b_j=0}a_j^2
\le\int x^2d\omega.
\end{aligned}
$$
所以纯下列以 $y_j=l$ 计入，纯上列只在二阶矩扣减，不能直接忽略。

令 $f(x)=x^{-\kappa}$，以 $P$ 表示 $P(\alpha)=f(\alpha),\,P(\beta)=f(\beta),\,P'(\beta)=f'(\beta)$ 的二次 Hermite 插值。其二次项系数 $f[\alpha,\beta,\beta]>0$，因为 $f''>0$。对所有 $x\ge\alpha$，
$$
f(x)-P(x)=(x-\alpha)(x-\beta)^2 f[\alpha,\beta,\beta,x]\le0.
$$
对 $\alpha<x<\beta$ 和 $x>\beta$ 都严格为负，因为 $f'''<0$；两节点取等。$\nu$ 的支撑全在 $\alpha$ 右侧，且不能全在 $\beta$，否则与 $\omega$ 的零、一阶矩相等而 $\omega(\{\alpha\})>0$ 矛盾。因此
$$
M:=\gamma^{-1}\int f\,d\nu
<\gamma^{-1}\int P\,d\nu
\le\gamma^{-1}\int P\,d\omega
=\gamma^{-1}\int f\,d\omega=\gamma^{-\kappa-1}.
\tag{2}
$$
交换两行也有对应的权重不等式。这不要求 $\kappa$ 为整数。

## 2. 图表示和高阶矩接触

对每个混合列令 $L_j$ **恰为 G06 (2) 的矩阵**，即
$$
L_j=A_j^{-1/2}(A_j^{1/2}K B_j K^*A_j^{1/2})^{1/2}A_j^{-1/2}.
$$
为免与 G06 用于极分解的 $W$ 混淆，以下使用 $K^*$ 而不另记 $W$。若把较大行上的低秩更新写成 $W R_j W^*$，则这里的 $W=K^*$、$R_j=L_j^{-1}$，不是 $L_j$。对纯下列置 $R_j=0$。对所有 $b_j>0$ 令
$$
T_j=Y+K^*R_jK,\qquad
F_j=\binom{R_j K}{I_n},\qquad \mu_j=\frac{b_j^2}{\gamma y_j^\kappa}.
$$
由 G06 (2)、(4)，混合列满足 $Q_j/\gamma=\mu_jF_jT_j^\kappa F_j^*$。纯下列由公共支撑取等，$l=\|Y\|_{\kappa+1}$、$B_j=b_j^2Y^\kappa/l^\kappa$，同式成立。纯上列保留余项，有
$$
Z^\kappa=\sum_{b_j>0}\mu_jF_jT_j^\kappa F_j^*
+\begin{pmatrix}P_0&0\\0&0\end{pmatrix},\qquad P_0=\gamma^{-1}\sum_{b_j=0}A_j\succeq0.
\tag{3}
$$
对任意下行单位向量 $u$，令 $\xi=(0,u)$。$F_j^*\xi=u$，$F_j^*Z\xi=T_ju$。在 (3) 两侧取 $\xi,\xi$ 或 $\xi,Z\xi$ 的矩阵元，得到
$$
\xi^*Z^\theta\xi=\sum_{b_j>0}\mu_j u^*T_j^\theta u,\qquad
\theta=\kappa,\ \kappa+1.
\tag{4}
$$
纯上余项因左向量的第一分量为零而消失。这里不直接声称 $\theta=\kappa+2$，那时余项可能非零。

## 3. 有限步生成

反设存在单位 $u$ 满足 $KY^r u=0$ 对 $0\le r<h$ 都成立。递推立即给出
$$
Z^r\xi=(0,Y^ru),\qquad T_j^r u=Y^ru,\qquad 0\le r\le h.
$$
拆成两个至多 $h$ 的幂再取内积，得到 $Z$ 在 $\xi$、$Y$ 与 $T_j$ 在 $u$ 的普通谱矩对整数 $0\le r\le2h$ 完全相同。

对 $\lambda>0$，由 Schur 补和逆矩阵反序，
$$
\xi^*(Z+\lambda I)^{-1}\xi
=u^*(Y+\lambda I-K^*(X+\lambda I)^{-1}K)^{-1}u
\ \ge\ u^*(Y+\lambda I)^{-1}u
\ \ge\ u^*(T_j+\lambda I)^{-1}u .
\tag{5}
$$
对 $2h-1<\theta<2h$，使用标量恒等式
$$
x^\theta=c_{\theta,h}\int_0^\infty \lambda^{\theta-2h}
\frac{x^{2h}}{x+\lambda}\,d\lambda,\qquad
c_{\theta,h}=\left(\int_0^\infty\frac{v^{\theta-2h}}{1+v}\,dv\right)^{-1}>0 .
$$
公式在 $x=0$ 也成立。每个固定 $\lambda$ 下，分式是次数至多 $2h-1$ 的多项式加 $\lambda^{2h}/(x+\lambda)$，因此谱矩相同和 (5) 给出分式期望的相同次序；在比较后再积分，不拆开可能发散的项。两端整数指数直接用普通矩相等。故
$$
\xi^*Z^\theta\xi\ge u^*Y^\theta u\ge u^*T_j^\theta u
\qquad(2h-1\le\theta\le2h).
\tag{6}
$$

因为 $2h-2<\kappa\le2h$，$\kappa,\kappa+1$ 至少一个落入此闭区间。对该 $\theta$，(4)、(6) 和 (2) 给出
$$
0<u^*Y^\theta u\le \xi^*Z^\theta\xi
\le M u^*Y^\theta u<u^*Y^\theta u,
$$
矛盾。这就证明了 (1)。特别地，即使 $Z$ 有核，也没有 $Y$ 的非零约化子空间可完全避开 $K^*$；结论比不带步数的循环性更强。对于 $m=1$，完整排除仍由 [U01](U01-scalar-output-row.md) 给出。对 $m,n\ge2$ 的剩余情形尚未证明一般上界。

