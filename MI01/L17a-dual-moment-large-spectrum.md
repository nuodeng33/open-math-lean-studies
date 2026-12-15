# L17a：双幂矩校准同时排除高、低指的大谱三射线极值

**定理。** 对每个有限 $T_0>3$，存在 $\rho(T_0)<1$。任取 $3<t\le T_0$，考虑两行任意有限输出维数上限、任意有限列数和相容列宽。若严格全局最坏点有三个线性无关的标量列外积，则以下两种情况均有
$$
 r:=\lambda_{\min}(H)/\lambda_{\max}(H)<\rho(T_0):
$$

* 下界：$p=2t/(t+1)$，$H=(C_p(T)C_p(T)^\top)^{1/(t+1)}$；
* 上界：$p=2t/(t-1)$，$H=(C_p(T)C_p(T)^\top)^{1/(t-1)}$。

不限制行长比、夹角、块秩及低指梯度的符号。只排除该类最坏点，未处理一般两列或中间谱；没有声称 $T_0\to\infty$ 一致。经典推导，未 Lean。方法是 [R02](R02-compression-potentials.md) 的互补行压缩势、[U52](U52-quartic-angular-window.md) 的谱基方法和 [L17](L17-skew-support.md) 的可动双幂核。在下界端使用带符号 Euler 对偶的行压缩，而不是直接套上界极值结论。

## 1. 同一方向的正定核

记 $K=t-1$，$s=t/K$，$j=t+1$（下界）或 $t-1$（上界），$S=C_p(T)C_p(T)^\top$，$Q=TT^*$。按 $\|S\|_{t/j}=1$ 归一，$\gamma=\|Q\|_{t/j}$，令
$$
 W=(Q/\gamma)^{1/j},\quad H=S^{1/j},\quad X=W^K,\quad S_0=H^K.
$$
$P$ 为较短行投影，等长任选；用于标量表时为相应坐标投影。由 [L05](L05-three-ray-lower-bound.md) §§1–3 或 [U04](U04-three-column-curvature.md) §§1–3，
$$
 \operatorname{tr}W^t=\operatorname{tr}H^t,\quad
 M:=\operatorname{tr}P W^t=\operatorname{tr}P H^t,\quad
 \mathcal D_t(W)\le\mathcal D_t(H).
$$
$H\succ0$ 且 $H_{12}>0$。对任一行 $P_i$，有
$$
 \|P_i X P_i\|_s < (S_0)_{ii}.                                 \tag{1}
$$
上界端 $X=Q/\gamma$，由块行三角不等式及 $\gamma>1$ 即得。下界端需另证：L05 (4) 给 $YY^*=\gamma W^K$、$JJ^\top=\gamma^2 H^K$，且即使有负槽和零原块仍有 $\|Y_{ik}\|_{2s}\le |J_{ik}|$；这里 $k$ 是列指标。故
$\gamma\|P_i X P_i\|_s\le\sum_k\|Y_{ik}\|_{2s}^2\le\gamma^2(S_0)_{ii}$，用 $\gamma<1$ 得 (1)。

设
$$
 J_j(x,y)=(xy)^{(t+j-1)/2}\frac{x-y}{x^j-y^j}
 \quad(x,y>0),\qquad
 \mathcal J_j(W)=\sum_{i,h}|P_{ih}|^2 J_j(x_i,x_h),
$$
在 $W$ 谱基取值；同点 $J_j(x,x)=x^t/j$，零端连续取零。此为正定核（即 Gram 半正定），因为 $(x-y)/(x^j-y^j)$ 是 $z^{1/j}$ 的一阶差商，等于
$\sin(\pi/j)/\pi$ 乘 $\int_0^\infty u^{1/j}/[(x^j+u)(y^j+u)]\,du$。先对正谱证明，再补零行列。由 $P^2=P$ 展开，有
$$
 \mathcal J_j(W)=
 \begin{cases}
 M/j+\mathcal D_{t/j}(W^j),& j=t+1,\\
 M/j-\mathcal D_{t/j}(W^j),& j=t-1 .
 \end{cases}
$$
因此低指用 L05 (8)、高指用 U04 (4)，同得 $\mathcal J_j(W)\le\mathcal J_j(H)$。

取 L17 对 $t,r$ 给出的 $a$，令 $b=t-a$，$\mathcal W_a(W)=\operatorname{tr}P W^a(I-P)W^b$。由 L17 (5)，$\mathcal W_a(W)\le\mathcal W_a(H)$。故对任意 $\lambda>0$、$\mu\ge0$、实 $\delta$ 及任一符号，均有
$$
 \mathcal J_j(W)-\lambda\operatorname{tr}P W^a P W^b
       +\delta M+\mu U_\pm(X)
 \ \le\ \mathcal J_j(H)-\lambda\operatorname{tr}P H^a P H^b
       +\delta M+\mu U_\pm(S_0),                                 \tag{2}
$$
其中 $U_-(X)=\operatorname{tr}(PXP)^s$，
$U_+(X)=\operatorname{tr}((I-P)X(I-P))^s-\operatorname{tr}X^s+sM$，两者比较来自 (1)。

## 2. 两幂互补只需固定一矩

把 $W,H$ 同除以 $\lambda_{\max}(H)$，随之重定义 $X,S_0,M$，保持上述比较。$P$ 在 $H$ 上的谱分布为
$\nu_0=w\delta_1+(1-w)\delta_r,\ 0<w\le1/2$。写 $m_h=\int x^h d\nu(x)$，$D_h=m_h(\nu_0)$。记 $V_\pm(\nu)$ 为 R02 §3 中对 $x\mapsto x^K$ 推前分布所取的标量压缩势（指数 $s=1+1/K$）。令
$$
 \mathcal E(\nu)=\iint J_j\,d\nu\,d\nu-\lambda m_a m_b+\delta m_t+\mu V_\pm(\nu).
$$
在 $\operatorname{ran}P$ 取 $P W^a P$ 的正交单位谱基 $e_n$，记 $W$ 在 $e_n$ 上的谱分布为 $\nu_n$。则 (2) 给
$$
 \sum_n\mathcal E(\nu_n)\le\mathcal E(\nu_0).                     \tag{3}
$$
确实，$\operatorname{tr}P W^a P W^b=\sum_n m_a(\nu_n)m_b(\nu_n)$，无须同时对角化两种压缩。$\mathcal J_j$ 展开 $P=\sum_n e_ne_n^*$ 后异向量项由核正定性非负。$U_-$ 用标量对角 Jensen，$U_+$ 用 R02 (7) 的对数迹表示再用对角 Jensen（两者对任何谱基都可），在标量端全部取等。

按同次性，任一非全零分布可缩放到 $m_a=D_a$。此时 $-\lambda m_a m_b$ 沿与 $\nu_0$ 的差只有线性项。由核正定性、$V_\pm$ 凸性和 R02 (9)，下式给出 $\mathcal E$ 在 $\nu_0$ 的变分加常数：
$$
\begin{aligned}
 f_0(x)&=2w J_j(x,1)+2(1-w)J_j(x,r),\\
 \ell^K&=1+r^K-D_K,\qquad B=r^K/\ell^K,\qquad C=D_K-B,\\
 Z_-(x)&=s D_K^{1/K} x^K,\qquad
 Z_+(x)=s\left(Bx+C x^K\frac{x-\ell}{x^K-\ell^K}\right),\\
 \Pi(x)&=f_0(x)-\lambda(D_b x^a+D_a x^b)+\delta x^t+\mu Z_\pm(x)+E.
\end{aligned}                                                       \tag{4}
$$
若 $\Pi$ 在 $1,r$ 双零，其他 $x\ge0$ 严格正，则沿 $\nu_0$ 的尺度伸缩求导有 $t\mathcal E(\nu_0)=\int x\Pi'(x)\,d\nu_0=0$。对已缩放分布，展开差即得 $\mathcal E(\nu)\ge\int\Pi\,d\nu\ge0$，等号迫其支撑限于两点，故由 $m_a=D_a$ 必为 $\nu_0$。由 (3) 撤销伸缩，每个 $\nu_n$ 都是 $\nu_0$ 的某个伸缩 $\xi_n\ge0$（含全零），且 $M$ 迫 $\sum_n\xi_n^t=1$。因此 $U_-(X)\ge \sum_n(\xi_n^K D_K)^s=D_K^s$，与 (1) 冲突。

## 3. 双节点 Hermite 的符号校准

以下令 $r\uparrow1$，对 $t\in(3,T_0]$、$w\in[0,1/2]$ 一致。对 $f$ 按
$$
 f(x)+A_f x^a+B_f x^b+C_f x^t+E_f
$$
在 $1,r$ 取值和一阶导数为零定义线性系数。改用合流差商 $[r],[r,r],[r,r,1],[r,r,1,1]$ 后，系数矩阵在 $r=1$ 趋向相应阶导数除阶乘；其行列式非零，因为幂 $0,a_0,t-a_0,t$ 的下降阶乘式给出 Vandermonde。这里 $a_0$ 见 L17 (2)，$t\downarrow3$ 时 $a\to1$ 亦由 $1<u<t-2$ 直接得到。故系数在所需邻域唯一且连续，合流估计对紧参数一致。所有涉及的函数在 $x=1$ 邻域光滑且导数连续，包括 $x=\ell$ 的可去奇点。

记 $\mathcal B(f)=D_a A_f-D_b B_f$。在 $r=1$，$Z_-\to s x^K,\ Z_+\to s x$，而 $\mathcal B(x^m)$ 的合流值为
$$
 -\frac{m(m-b)(m-t)}{a(a-b)(a-t)}
 +\frac{m(m-a)(m-t)}{b(b-a)(b-t)},
$$
此式按 $a=a_0,\ b=t-a_0$ 代入，由幂指数上的 Lagrange 插值得到。$1\le a<b\le K$，所以 $m=K$ 给严格正，$m=1$ 给严格负，包含 $t=3$ 的 $a=1,b=K$ 情形。

对 $f_0$，在合流处取 $v=(\log x)/2$，$u_0=t-2a_0$。定义
$$
 \delta_0=\frac{(j^2-1)/3+u_0^2}{j(t^2-u_0^2)}>0,\qquad
 \lambda_0=\delta_0+1/j .
$$
则 $A_0=B_0=-\lambda_0,\ C_0=E_0=\delta_0$：事实上合流切势除以 $2x^{t/2}$ 后恰为
$$
 \frac{\sinh v}{\sinh(jv)}-\lambda_0\cosh(u_0v)+\delta_0\cosh(tv),    \tag{5}
$$
由偶性及常数、二次项抵消而至少四重零。特别地 $\mathcal B(f_0)\to0$。故只要 $r$ 充分接近 1，可选相反号的 $\mathcal B(Z_\pm)$、$\mu=-\mathcal B(f_0)/\mathcal B(Z_\pm)\ge0$（零时取 $\mu=0$），使 $f=f_0+\mu Z_\pm$ 满足 $\mathcal B(f)=0$，并有 $\mu\to0$。这恰给出 (4) 的
$$
 \lambda=-A_f/D_b=-B_f/D_a>0,\qquad \delta=C_f,\qquad E=E_f .
$$

## 4. 全半轴严格性

对任意实 $j>1$，有
$$
 \frac{\sinh v}{\sinh(jv)}
 \ \ge\ j^{-1}\!\left(1-\frac{j^2-1}{6}v^2\right).
$$
因 $z\coth z\le1+z^2/3$（乘 $\sinh z$ 展开，$z^{2n+1}$ 的差系数为 $4n(n-1)/(3(2n+1)!)$），对 $\log(\sinh z/z)$ 在 $|v|,j|v|$ 间积分再用 $e^{-x}\ge1-x$ 即得。又
$\delta_0 t^2-\lambda_0u_0^2=(j^2-1)/(3j)>0$，故 (5) 不小于
$$
 \sum_{n\ge2}(\delta_0 t^{2n}-\lambda_0 u_0^{2n})v^{2n}/(2n)! .
$$
各系数严格正。于是合流势在 $x=1$ 具有严格正四阶系数，并在其余正半轴严格正。合流时 $x=0$ 处值 $\delta_0>0$，无穷端除以 $x^t$ 也趋向 $\delta_0$。

这些性质可一致传回 $r<1$。在 $x=1$ 的一个固定邻域，$\Pi^{(4)}>0$ 由连续性及紧性成立，故双节点插值余项 $\Pi(x)=(x-1)^2(x-r)^2\Pi^{(4)}(\xi)/24$ 给出所需方向。两尾只需 $f_0,\mu Z_\pm\ge0$、$E,\delta$ 一致正及 $a,t-b$ 一致远离零；其余闭紧区用连续性。由此 (4) 的严格切势成立，应用 §2 完成证明。
