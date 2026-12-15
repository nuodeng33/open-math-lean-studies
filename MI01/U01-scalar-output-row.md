# MI‑01，U01：一维聚合行支持的上界（经典证明草案）

2026-12-15，Dot 内部独立上界路线。以 G04/G05（d8c2c64d48574e17cc8fb13a2321888f19327ebb）为起点。下述推导不使用数值拟合，不是 Lean 检查；未断言原创。外部边界：Ma 的 paired Gram 结论可用于最后一步，本文还给出独立的初等收尾。

## 命题

若一侧聚合输出行支持维数至多一，则对任意有限列数、任意矩形复块和 $p>2$，上界 $\|T\|_p\le\|C_p(T)\|_p$ 成立。更强地，若一侧聚合输出支持正好一维、另一侧大于一维，压缩表有混合列且标量 Gram 满秩，则严格不等号成立。

## 1. 极值与图表示

设 $s=p/2>1,\ \kappa=1/(s-1)>0,\ t=\kappa+1$。在固定的 $1$ 和 $N$ 两行输出空间上考虑允许任意列数及列宽的 G04 全局极值，$\|S\|_s=1,\ \|Q\|_s=\gamma$。如果某个反例存在，则某个这样的极值有 $\gamma>1$。删去第二行的聚合公共零空间；空行直接用三角不等式。无混合列时 $Q$ 分块对角，逐行用三角不等式即可；$\operatorname{rank} S=1$ 时 $\|S\|_s=\operatorname{tr} S=\sum_j (a_j^2+b_j^2)$，而每列 Gram 的 Schatten $s$ 范数等于该列右 Gram 之范数，后者由三角不等式不超过 $a_j^2+b_j^2$。若两行皆一维，$Q$ 和 $S$ 有相同对角，且 $|Q_{12}|\le S_{12}$，由二阶特征值公式即得。以下设 $N\ge2$、存在混合列、$S\succ0$。

沿用 G04：
$$
Z=Q^{s-1}/\gamma^{s-1}=\begin{pmatrix}z&w^*\\w&D\end{pmatrix},
\quad H=\gamma S^{s-1}=\begin{pmatrix}h&k\\k&l\end{pmatrix}.
$$
$D\succ0$，$w\ne0$（G05）。每列均接触共用支撑 $\operatorname{tr}(ZR)\le ha^2+2kab+lb^2$，且任一 $b>0$ 的列的下边际为 $b^2 B$，$B\succ0,\ \|B\|_s=1$。上边际为标量 $a^2$。给定边际，最大化的交叉块下半为 $abBw/\sqrt{w^*Bw}$，源自 PSD 约束和 Cauchy–Schwarz，且唯一。

不存在纯上列。否则 $h=z$，对任意 $B\succeq0,\ \|B\|_s=1$ 令 $a/b\to\infty$ 得 $k\ge \sqrt{w^*Bw}$，即 $k\ge\|w\|_2$。但对混合接触列 $\sqrt{w^*Bw}<\|w\|_2$，因 $B\succ0$ 且 $N\ge2$；又 $l\ge\|D\|_t$，不可能接触。

于是每列 $b_j>0$（略去全零列）。令
$$
q_j=\frac{a_j}{b_j\sqrt{w^*B_j w}}\ge0,\qquad
T_j=D+q_jww^*,\qquad
Y_j=\binom{q_j w^*}{I}.
$$
则 $Q_j=b_j^2 Y_j B_jY_j^*$。固定 $a_j,b_j$，对 $B$ 最大化 $b_j^2\operatorname{tr} DB+2a_jb_j\sqrt{w^*Bw}$，在正定接触点作 Lagrange 微分得 $T_j=c_j B_j^{s-1}$，其中 $c_j=\|T_j\|_t>0$。此式也包含 $a_j=0$。因此有关键矩阵恒等式
$$
Z^\kappa=\sum_j\mu_jY_jT_j^\kappa Y_j^*,\qquad
\mu_j=\frac{b_j^2}{\gamma c_j^\kappa}>0. \tag{U1}
$$
至少有两个不同的 $q_j$，否则 $T_j$ 因而 $B_j$ 相同，$a_j/b_j$ 相同，与 $S\succ0$ 矛盾。由 $T_j\succ0$，$\ker Z=\bigcap_j\ker Y_j^*$；两个不同 $q_j$ 和 $w\ne0$ 说明交集为零，故 $Z\succ0$。

## 2. 循环空间与连续的高阶谱矩

在 $\mathcal K=\operatorname{span}\{w,Dw,D^2w,\ldots\}$ 上限制 $D,T_j$，并在 $\mathbb C\oplus\mathcal K$ 上限制 $Z$。这些空间约化相应矩阵，且 $Y_j$ 相容，故 (U1) 在限制后仍成立。设 $n=\dim\mathcal K$。

若 $n=1$，令 $\eta$ 为 $w$ 方向单位向量。$D$ 和各 $T_j$ 都在 $\mathbb C\eta\oplus\eta^\perp$ 下分块对角；$Q$ 仅沿 $\eta$ 耦合上行。用 Ma 的 paired Gram 定理即可，也可见 §4 的直接论证。以下反设 $n\ge2$。

取单位向量 $u\in\mathcal K$ 垂直于 $w,Dw,\ldots,D^{n-2}w$；令 $\xi=(0,u)$，$e=u^*Du$。因 $w$ 在 $\mathcal K$ 上循环，$w^*D^{n-1}u\ne0$。对 $0\le r\le n-1$，$Z^r\xi=(0,D^ru)$；并且对所有 $v$ 有 $Y_j^*Z(0,v)=T_jv$。递推即得
$$
Y_j^*Z^r\xi=T_j^r u,\qquad 0\le r\le n. \tag{U2}
$$
末一步只要求 $Z^{n-1}\xi$ 上分量为零，不要求 $Z^n\xi$ 也如此。

用 $\rho_{A,v}$ 表示矩阵 $A$ 在向量 $v$ 的有限谱测度，即 $\int f\,d\rho_{A,v}=v^*f(A)v$。取
$$
\sigma=\rho_{Z,\xi}-\sum_j\mu_j\rho_{T_j,u},\qquad d\tau(x)=x^\kappa\,d\sigma(x).
$$
用 $Z^r\xi,Z^h\xi$ 分别在 (U1) 左右作内积，(U2) 给出 $\int x^{r+h}\,d\tau=0$，$0\le r,h\le n$，即
$$
\int P(x)\,d\tau(x)=0\qquad(\deg P\le2n). \tag{U3}
$$
同时 $u\perp w$，故 $\xi^*Z\xi=u^*T_ju=e$，无须 $\sum_j\mu_j=1$ 就有
$$
\int(x-e)\,d\sigma(x)=0. \tag{U4}
$$

## 3. 矩的符号矛盾

上述有限谱都在正半轴。$\lambda_0=\lambda_{\min}(Z|_{\mathbb C\oplus\mathcal K})<\lambda_{\min}(D|_{\mathcal K})\le e$：限制后的 $D$ 谱简单且每个特征方向都与 $w$ 不正交，故在上行和最小特征方向组成的二维压缩上已有严格下降。又 $T_j\succeq D$。首原子 $\lambda_0$ 在 $\rho_{Z,\xi}$ 中权重严格正：$u$ 在 $D|_{\mathcal K}$ 的每个特征方向都有非零分量（若缺一个，垂直于 $w,\ldots,D^{n-2}w$ 的 $n-1$ 个方程给余下分量一个可逆 Vandermonde 系统）；故 $Z^r\xi$ 在 $0\le r<n$ 张成整个下行，而 $Z^n\xi$ 上分量非零。即 $\xi$ 为限制后 $Z$ 的循环向量。

按支撑递增排列并消去零权重后，$\tau$ 首原子为正，正原子至多 $n+1$ 个，故至多 $2n+1$ 次变号。由 (U3) 必恰有 $2n+1$ 次变号：若少于这个数，在每处变号的两个相邻原子间选一个根，乘出适当正负号、次数至多 $2n$ 的实多项式，与权重处处同号，积分严格正，矛盾。

恰有 $2n+1$ 次变号意味着有 $n+1$ 个正号块。因此每个正号块都只有一个原子，特别地首正号块只含 $\lambda_0<e$。在上述变号间隙各选一个正节点 $t_0<\cdots<t_{2n}$，首节点还可令 $t_0<e$。在这些节点对 $g(x)=(x-e)x^{-\kappa}$ 作次数至多 $2n$ 的插值 $L$。设 $f(x)=x^{-\kappa}$。对任意支撑原子 $x$，差商恒等式给出
$$
g[t_0,\ldots,t_{2n},x]
=(t_0-e)f[t_0,\ldots,t_{2n},x]+f[t_1,\ldots,t_{2n},x]>0.
$$
这是因为正半轴上 $f$ 的奇数阶差商严格负、偶数阶严格正（差商中值定理），且 $t_0<e$。所以 $g(x)-L(x)$ 与 $\prod_{i=0}^{2n}(x-t_i)$ 同号，首原子为负，每处变号后均与 $\tau$ 的权重严格反号。这给出 $\int(g-L)d\tau<0$，而 (U3)、(U4) 给出同一个积分为零。矛盾。

## 4. 一维循环空间的直接收尾

当 $n=1$ 且 $N\ge2$，写 $D=d\eta\eta^*\oplus D_\perp$。由 (U1) 在 $\eta^\perp$ 上限制有 $D_\perp^\kappa=(\sum_j\mu_j)D_\perp^\kappa$，故 $\sum_j\mu_j=1$。只考察上行与 $\eta$ 的二维平面，令 $\xi=(0,\eta)$，$e=d$。重用 (U2) 至 $r=1$，得到 $\int x^r d\tau=0$，$r=0,1,2$；这里 $T_j$ 的限制为正标量 $d+q_j\|w\|^2$。这次低阶恒等式换成 $\int d\sigma=1-\sum_j\mu_j=0$。依然首原子严格正，正原子至多两个。故恰三次变号。在变号间隙选三个正节点，对 $f(x)=x^{-\kappa}$ 作二次插值，三阶差商严格负，故误差在首原子为正，随后与 $\tau$ 权重同号，积分严格正，与两种矩恒等式矛盾。

综上，$N\ge2$ 时不能存在混合、$S\succ0$ 的上述极值。这不仅排除严格违例，且在相应条件下排除等号：若某个该类矩阵取等，已证全局上界且该例即为固定输出维度的全局极值，再次矛盾。无外部 paired 结论依赖。严格性以删去聚合公共零空间后的真实维数为准。

