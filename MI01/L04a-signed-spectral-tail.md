# L04a：非零签块的距离对偶与奇异值递推

**范围。** 沿用 [L04](L04-unused-output-axis.md) 未正则化严格全局最小值、共同输出上限 $N,N$ 和 [L01b](L01b-singular-Schur-inertia.md) 的真实行支持记号。设 $1<p<2$，$s=p/2$，$q=p/(p-1)>2$，$r=p/(2-p)$。只研究两正列与一条严格上签列 $\sigma$，且 $A_\sigma\ne0$。假设 $m<n$，故上行必有未用输出轴。这里给出必要条件而非全题解答，非 Lean。

记 $a_j=\|A_j\|_p,\ b_j=\|B_j\|_p,\ J=S^{s-1}C$，$\lambda=\operatorname{tr}Q^s/\operatorname{tr}S^s<1$，并取**包含槽范数幂**的 Euler 系数
$$
 \alpha_j=\lambda J_{1j} a_j^{1-p},\qquad
 \beta_j=\lambda J_{2j} b_j^{1-p}.
$$
所以 $\alpha_1,\alpha_2>0,\ \alpha_\sigma<0$，所有 $\beta_j>0$。定义
$$
 \theta_i=\alpha_i^{r+1}\quad(i=1,2),\qquad
 \eta_j=\beta_j^{r+1},\qquad A_0=\theta_1+\theta_2.
$$
下文推出 $0<A_0<1$。取 $t_*>0$ 为
$$
 (A_0+t_*^2)^{q/2}+|\alpha_\sigma|^{-1/(p-1)}t_*^q=A_0 \tag{1}
$$
的唯一正根，并设
$$
 C_*=\left(\frac{\sqrt{\theta_1\eta_1}+\sqrt{\theta_2\eta_2}}
                  {\sqrt{\eta_\sigma}\,t_*}\right)^{1/(p-1)} .
$$
记 $d=\dim\ker Q$，把 $B_\sigma$ 的非零奇异值升序排列为 $0<\rho_1\le\cdots\le\rho_{n-d}$。则
$$
 \boxed{\ \rho_{\,m+d+2k+1}\ \ge\ C_*\,\rho_{k+1}
 \qquad(k\ge0,\quad m+d+2k+1\le n-d).\ } \tag{2}
$$
特别地，$Q\succ0$ 时从 $k=0$ 起即有 $\rho_{m+1}\ge C_*\rho_1$；迭代得 $\rho_{1+m(2^\ell-1)}\ge C_*^\ell\rho_1$（下标不超过 $n$）。不假定 $C_*>1$；当 $C_*\le1$ 时这条递推本身无额外限制。

## 1. 允许新行不在已有行空间内

令 $\mathcal K_j=\ker A_j$，$\Pi_j$ 为对应投影，$H_j=B_j|_{\mathcal K_j}$。向上行空轴填入任意 $\sqrt\delta\,z^*$，$z=(z_1,z_2,z_\sigma)$ 按输入列空间直和分块。对整个右 Gram 和各个上块右 Gram 分别应用 [L01a](L01a-common-missing-space.md) §2 的秩一扰动公式，分子 $\delta^s$ 项为 $\|\Pi_{\ker T}z\|^p$，分母乘 $\lambda$ 后的对应项为 $\sum_j\alpha_j\|\Pi_j z_j\|^p$。故
$$
 \sum_j\alpha_j\|\Pi_jz_j\|^p\le\|\Pi_{\ker T}z\|^p .
$$
固定 $u_j=\Pi_j z_j$，对其余分量取下确界。右侧是到 $\operatorname{ran}T^*$ 的距离的 $p$ 次方；在 $\bigoplus_j\mathcal K_j$ 投影后，$T^*(x,y)$ 的上行贡献消失，只余 $(H_j^*y)_j$。故等价地
$$
 \sum_{i=1,2}\alpha_i\|u_i\|^p
 \le \inf_y \sum\nolimits^{\!*}_j\|u_j-H_j^*y\|^p
      +|\alpha_\sigma|\|u_\sigma\|^p,
 \qquad
 \sum\nolimits^{\!*}_j\|v_j\|^p:=\left(\sum_j\|v_j\|^2\right)^{p/2}. \tag{3}
$$
特别注意右侧是欧氏直和范数，不是各列 $p$ 次幂相加。

在 $u_1,u_2$ 固定时，再对 $u_\sigma$ 取下确界。对任意 $z_i\in\mathcal K_i$，$i=1,2$，令
$$
 t=\left\|H_\sigma^\dagger (H_1z_1+H_2z_2)\right\|.
$$
则 $H_1z_1+H_2z_2\in\operatorname{ran}H_\sigma$，并且
$$
 \left(\|z_1\|^2+\|z_2\|^2+t^2\right)^{q/2}
       +|\alpha_\sigma|^{-1/(p-1)} t^q
 \le\sum_{i=1,2}\alpha_i^{-1/(p-1)}\|z_i\|^q. \tag{4}
$$

**对偶证明。** 把 (3) 右侧所有自由变量写为 $v_j=u_j-H_j^*y$ 和 $u_\sigma$；固定 $u_1,u_2$ 后可行变量满足 $u_i=v_i+H_i^*y$、$u_\sigma=v_\sigma+H_\sigma^*y$。在直和变量 $(v,u_\sigma)$ 上取范数 $(\|v\|_2^p+|\alpha_\sigma|\|u_\sigma\|^p)^{1/p}$。由 (3)，线性泛函 $\sum_{i=1,2}z_i^*u_i$ 在上述可行子空间上定义良好，范数不超过 $(\sum_i\alpha_i^{-1/(p-1)}\|z_i\|^q)^{1/q}$（对所有 $u_i$ 同时考虑；若同一 $(v,u_\sigma)$ 有两种表示，取差用 (3) 即得唯一的 $u_1,u_2$）。用 Hahn–Banach 作等范数延拓。比较任意 $v_j,y$ 的系数，延拓必为
$$
 z_1^*v_1+z_2^*v_2+z_\sigma^*v_\sigma-z_\sigma^*u_\sigma,\qquad
 H_\sigma z_\sigma=-H_1z_1-H_2z_2.
$$
对偶直和范数即 (4) 左边的 $q$ 次根，其中 $t$ 暂取 $\|z_\sigma\|$；取最小范数解只会降低它，得到 (4)。

## 2. 共用子空间与压缩逆幂

记 $Z=Q^{s-1}$ 在核上取零，$K=Z_{12}$，$\ker Q=\{(x,Rx):x\in U\}$，$V=R U$，$\dim U=\dim V=d$。由 L01a、L01b，正列 $B_i$ 满行秩，签列 $\operatorname{ran} B_\sigma=V^\perp$，且对每列
$$
 A_j=-L_j^{-1}K B_j,\qquad L_j=Z_{11}-\alpha_j(A_jA_j^*)^{s-1}.
$$
其中 $L_\sigma\succ0$，$L_i$ 可逆且在 $U^\perp$ 上的压缩正定，不能假定整个 $L_i$ 正定。$K$ 的行秩为 $m$，而 $A_\sigma$ 的秩为 $m-d$。因此 $\operatorname{rank} K|_{V^\perp}=m-d$，维数计算给
$$
 \mathcal E=\ker K\subseteq V^\perp,\qquad
 \dim\mathcal E=n-m,\qquad \operatorname{ran}H_j=\mathcal E
$$
对三列均成立。对 $y\in\mathcal E$，任何 $B_jz=y$ 的解都自动满足 $A_jz=0$，故 $H_j^\dagger y=B_j^\dagger y$。

令 $Y_j=\beta_j(B_jB_j^*)^{s-1}$，在核上仍取零。Euler 给
$$
 Y_j v=(Z_{22}-K^*L_j^{-1}K)v\quad(v\in V^\perp),\qquad
 Y_j y=Z_{22}y\quad(y\in\mathcal E),\quad
 \|B_j^\dagger y\|^2=\eta_j^{-1}\langle y,Y_j^{r+1} y\rangle . \tag{5}
$$
最后一式由 $r+1=1/(1-s)$ 得到。

取非零 $y\in\mathcal E$，在 (4) 中令 $z_i=\sqrt{\theta_i}\, B_i^\dagger y/\|B_i^\dagger y\|$。则右侧为 $A_0$，且
$$
 0<t=
 \sum_{i=1,2}\sqrt{\frac{\theta_i\eta_i}{\eta_\sigma}}\,
 \sqrt{\frac{\langle y,Y_\sigma^{r+1} y\rangle}
              {\langle y,Y_i^{r+1} y\rangle}} . \tag{6}
$$
故 $A_0^{q/2}<A_0$，证得 $0<A_0<1$。由严格单调性，(1) 唯一定义 $t_*$，(6) 满足 $t\le t_*$。

## 3. 谱尾递推

首先，在 $V^\perp$ 上有压缩序
$$
 \left.Y_i\right|_{V^\perp}^{\rm comp}\preceq \left.Y_\sigma\right|_{V^\perp} . \tag{7}
$$
事实上对 $v\in V^\perp$，正列选 $z$ 使 $B_i z=v$。共同缺失空间给 $A_i z\perp U$，故 $L_i^{-1}K v\in U^\perp$；签列同理由 $\operatorname{ran}A_\sigma\subseteq U^\perp$ 得出。令 $D_i,D_\sigma$ 为各 $L$ 在 $U^\perp$ 上的压缩，$K_0=\pi_{U^\perp}K|_{V^\perp}$。因此在 $V^\perp$ 上 $K^*L_j^{-1}K$ 的压缩就是 $K_0^*D_j^{-1}K_0$。$L_\sigma-L_i\succ0$ 且 $D_\sigma\succ D_i\succ0$，由逆序和 (5) 得 (7)。

把 $Y_\sigma$ 的正特征值降序记为 $\xi_1,\ldots,\xi_{n-d}$。由 (7) 与有限维极小极大原理，$Y_i$ 的第 $k+d+1$ 大特征值至多 $\xi_{k+1}$。取 $M=m+d+2k+1\le n-d$。在 $V^\perp$ 内，$\mathcal E$ 的余维为 $m-d$；先取 $Y_\sigma$ 的前 $M$ 个特征方向，交 $\mathcal E$，再要求正交于两个 $Y_i$ 各前 $k+d$ 个特征方向。仍有维数至少
$$
 M-(m-d)-2(k+d)=1 .
$$
对其中任一非零 $y$，由 (5) 的公共作用及谱展开，
$$
 \frac{\langle y,Y_\sigma^{r+1}y\rangle}
      {\langle y,Y_i^{r+1}y\rangle}
 \ge \frac{\xi_M^{r-1}\|Y_\sigma y\|^2}{\xi_{k+1}^{r-1}\|Y_i y\|^2}
 =\left(\frac{\rho_{k+1}}{\rho_M}\right)^{2(p-1)} ,
$$
因为 $\xi_j=\beta_\sigma\rho_j^{p-2}$ 且 $(2-p)(r-1)=2(p-1)$。代回 (6) 得 (2)。这里不把 Loewner 序错误地穿过大于一次的幂。

**验收边界。** $A_\sigma=0$ 时权 $\alpha_\sigma$ 无定义，不能套用 (1)–(7)。$m=n$ 时 $\mathcal E$ 为零，不产生 (6)。这是一项可反驳候选极值的谱形状检验，不是所有最坏点的矛盾。[配套脚本](check_l04a.py)用有理数给出 $p=8/5$、假设最坏比 $9/10$ 的三列标量数据，使 $C_*>4$；不主张这些数据由实际极值实现。
