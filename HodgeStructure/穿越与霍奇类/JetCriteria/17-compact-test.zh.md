# 在整个参数空间消去边界，避免对代数类作本原投影

**手证，待独立复核。** 沿用[第 15 份](./15-singular-forms.zh.md)的 $X,L,n=2p\ge4$。令 $P\subset |L^d|$ 为不可约闭子簇，$M=\dim P$，余维
$$
 c_0\le(1-\varepsilon)\frac{d^p}{p!}.
$$
$d$ 充分大，特别 $M>n$。记 $h$ 为参数空间超平面类，$l=d\,c_1(L)$，$Y_P\subset X\times P$ 为普遍截面，$D=l+h$。假设 $P$ 有稠密光滑开集 $U$，在其上 $Y_U$ 光滑，且有
$$
 \gamma\in \operatorname{Hdg}^p(X\times U),\qquad
 \gamma|_{Y_U}=\operatorname{cl}(z),\qquad
 z\in CH^p(Y_U)_\mathbb Q.
 \tag{1}
$$
这里 $\operatorname{Hdg}^p$ 对光滑开簇指权 $2p$ 的有理 $(p,p)$ 类。

**结论。** $\alpha=\gamma|_{X\times\{u\}}$ 在 $X$ 上代数。可以从 $z$ 的闭包给出显式有理代数循环。没有假定 $\alpha$ 本原、低一次的霍奇猜想或标准猜想。以下给出证明。

## 1　不先切到曲线

记
$$
 a=M+p-1,\qquad
 \lambda=\sum_{j=0}^{M-1}(-l)^j h^{M-1-j}.
 \tag{2}
$$
于是 $D\lambda=h^M$，因为 $l^M=0$。若 $\bar z$ 为 $z$ 在 $Y_P$ 中的闭包，$\pi_X:Y_P\to X$ 为投影，所求公式为
$$
 \boxed{\quad\alpha=\frac{1}{\deg P}\operatorname{cl}
  \left((\pi_X)_*(\lambda\cap\bar z)\right).\quad} \tag{3}
$$
超平面类按 Cartier 算子作用，所以此式不要求 $Y_P$ 光滑。

取 $\rho:\widetilde P\to P$ 光滑射影解消，在 $U$ 上为同构。由权的严格性、光滑紧化的最低权比较及纯可极化霍奇结构的半单性，$\gamma$ 有有理霍奇提升 $\bar\gamma$ 到 $X\times\widetilde P$。记 $\widetilde Y$ 为拉回的 Cartier 关联，$r:\widetilde Y\to Y_P$。考虑
$$
 \Delta=[\bar z]-r_*(\bar\gamma|_{\widetilde Y}\cap[\widetilde Y])
     \in H_{2a}(Y_P,\mathbb Q).
 \tag{4}
$$
因 (1)，它在 $Y_U$ 的 Borel–Moore 同调为零。这里是在关联**自身**取差。只在 $X\times P$ 上取差会失去支撑处于关联内的信息。

对第二项乘 $\lambda$ 并推到 $X$，由 Cartier 关联的基本类和投影公式得到
$$
 \mathrm{pr}_{X,*}\bigl(\lambda D\,\bar\gamma\bigr)
       =\mathrm{pr}_{X,*}(h^M\bar\gamma)=(\deg P)\alpha .
$$
正底次数的所有 Künneth 项都消失。故只须证明
$$
 \int_\Delta \lambda\,\mathrm{pr}_X^*\beta=0
 \tag{5}
$$
对每个 $\beta\in H^{p,p}(X)$ 成立。两边均为 $(p,p)$ 类，故这些检验足够。

## 2　对每个边界来源作维数计算

由 Borel–Moore 定位，$\Delta$ 来自 $Y_{P\setminus U}$。它是权 $-2a$ 的 $(-a,-a)$ 类。对射影簇，$H_{2a}$ 的最低权 $-2a$ 部分由有限多个光滑射影来源的同次同调生成。可由解消正合列按维数归纳，解消和坏集的后继项来自例外集的 $H_{2a-1}$，其权至少 $-2a+1$。由权的严格性及纯可极化结构半单性，(4) 可写为有限和
$$
 g_*(\eta\cap [Z]),\qquad
 g:Z\longrightarrow Y_{P\setminus U},\quad
 \eta\in\operatorname{Hdg}^{\dim Z-a}(Z),
 \tag{6}
$$
其中 $Z$ 光滑不可约射影。像维小于 $a$ 的项推前已经为零。

令该项的参数像为 $W_0\subset P\setminus U$，$\dim W_0=s=M-c$。一条纤维维数 $n-1$，故 $a\le s+n-1$，即
$$
 1\le c\le p,\qquad q=p+1-c,\qquad
 a=s+n-q,\qquad N=\dim (X\times W_0)=s+n .
$$
取 $W_0$ 的光滑射影解消 $W$。用 $Z\dashrightarrow W$ 的图解消代替 $Z$，并拉回 $\eta$。双有理投影公式保持 (6)。现在 $g:Z\to X\times W$ 的像在对应的关联 $Y_W$ 内，其像维仍至少 $a$。

## 3　只需参数像中足够大的一块

令 $\phi:W\to |L^d|$，$S\subset W$ 是微分余维至多
$(1-\varepsilon/2)d^p/p!$ 的开部。记 $\mathcal E=W\setminus S$。则
$$
 \dim\phi(\mathcal E)<s-q
 \quad\text{对充分大的 }d .
 \tag{7}
$$
确实，对 $\mathcal E$ 的任意不可约分量，在其一般光滑点处，像的维数至多为 $\operatorname{rank}d\phi$，由特征零的泛光滑性成立。因此其像在整个线性系中的余维大于 $(1-\varepsilon/2)d^p/p!$。与 $c_0+c+q=c_0+p+1$ 比较即得 (7)。不能仅因 $\mathcal E$ 在 $W$ 中是真闭集就断言其像余维足够大，解消例外除子必须按这个秩估计处理。

于是 $h^{s-q}$ 在 $W$ 上可由完全位于 $S$ 的紧支撑类
$$
 \kappa\in H_c^{s-q}(S,\Omega_S^{s-q})
$$
表示。取一般余维 $s-q$ 的参数线性空间，按 (7) 避开坏像，用完整交的积分流给出其类。也可用紧支撑 Dolbeault 代表。所有紧支撑层上同调以下均为复解析层上同调。

## 4　紧支撑测试的构造

写 $A=X\times S$，$\pi:A\to S$。仍记 $D=l+h$。在 $A$ 上取
$$
 \theta=\kappa\,(-l)^{c-1}\,\beta
      \sum_{i=0}^{q}(-l)^i h^{q-i}
 \ \in H_c^a(A,\Omega_A^a).
 \tag{8}
$$
这里 $\pi$ 适当，故底上的紧支撑类可拉回。该类延零到 $X\times W$ 后是 $\lambda\beta$。确实 (2) 中 $j<c-1$ 有 $h^{M-1-j}=0$，$j>p$ 有 $l^j\beta=0$，其余恰是 (8)。尤其
$$
 D\theta=0\quad\text{于 }H_c^{a+1}(A,\Omega_A^{a+1}).
 \tag{9}
$$
直接相乘只有 $\kappa h^{q+1}$ 和 $l^{p+1}\beta$ 两个端项，分别因 $S$ 和 $X$ 的维数为零。这里证明的是紧支撑群内部的零，不只是在延零后的零。

## 5　真正用到的上同调消失

令 $\mathcal G^{a+1}$ 为 $A$ 上由普通 $(a+1)$ 形式和 $(d f/f)\wedge\Omega_A^a$ 局部生成的相干层，$f$ 是关联 $Y_S$ 的局部方程，微分为总微分。记 $\mathcal J$ 为其留数像，即有序列
$$
 0\to\Omega_A^{a+1}\to\mathcal G^{a+1}\to\mathcal J\to0 .
 \tag{10}
$$
以下证明
$$
 H_c^a(A,\mathcal G^{a+1})=0 .
 \tag{11}
$$

对每个 $t\in S$，令 $E_t=\Omega_X^1\oplus(T_t^*S\otimes\mathcal O_X)$。按第 15 份定义 $M_{r,t}$，此处
$r=N-(a+1)=q-1=p-c$。有
$$
 H^i(X,M_{r,t})=0\qquad(i\ge p).
 \tag{12}
$$
$i=p$ 正是第 15 份，$\varepsilon$ 换成 $\varepsilon/2$。若 $p<i\le2p$，仍用该篇 (4) 的超平面下降，同时把上同调次数减一。切 $p$ 次后切片维数为 $p$，Green 使余维为零，此时总关联光滑。在切片上要证的次数为 $i-p$，处在 $1,\ldots,p$。直接用同篇 (3) 的同一 Serre 对偶，取 Otwinowska 命题 1.2 中的 $q_{\rm Ot}+1=p-(i-p)$，包含 $q_{\rm Ot}=-1$。仿射参数的微分像余维至多一，满足该处界。往回各次的误差支撑维数均低于所需次数，完全相同的正扭转递降给出 (12)。这些次数和 $r$ 都只有有限种取值。

这里必须处理非平坦基变换。普通纤维 $\mathcal G^{a+1}|_{X_t}$ 满射到 $M_{r,t}$，由生成元即见。其核及所有更高的导出纤维层都只支撑在 $Z(\tau_t)$ 上。在其外，总除子光滑或者没有除子。对数层局部自由，且它在普通带一次极点形式丛内的商是光滑总除子上的局部自由层。总除子对参数平坦，故取纤维保留此包含。按第 15 份给出的 Hilbert 函数估计，$\dim Z(\tau_t)\le p-1$。所以即使在非平坦点，导出纤维的第 $i\ge p$ 次超上同调仍由 (12) 消失，负次 Tor 只会进一步降低总次数。

$\pi$ 为适当光滑投影，$A$ 光滑，$\mathcal G^{a+1}$ 完美。由导出换底及局部最小自由复形或 Nakayama 引理，
$$
 R^i\pi_*\mathcal G^{a+1}=0\qquad(i\ge p).
$$
适当比较给解析结论。紧支撑 Leray 中底的相干上同调次数至多为 $s$，例如在光滑拟射影底上取代数向量丛有限解消再用紧支撑 Dolbeault 复形。由于 $a-s=p+c-1\ge p$，得到 (11)。

## 6　消去每个边界来源

把 (8) 的 $\theta$ 乘形式上的 $df/f$ 再取留数，得 $\theta'\in H_c^a(A,\mathcal J)$。这个映射在层上有定义，因为更换局部方程的差为普通形式。序列 (10) 的连接在 $\theta'$ 上为 $\pm D\theta$。确实局部提升的差是转移函数的对数微分楔积。由 (9)、(11) 得 $\theta'=0$。

将 $g$ 限制到 $Z_S$。环境 $a$ 形式拉回到光滑 $Z_S$ 时通过 $\mathcal J$。在总除子光滑处，$\mathcal J$ 的生成定义说明拉回杀掉留数为零的形式。总奇点集的维数至多 $s+p-1<a$，因各纤维上的 $\tau_t$ 零集满足该界。因此 $g(Z_S)$ 不全在奇点集内，稠密开部的消失由 $\Omega^a_{Z_S}$ 局部自由推广到全体。这也说明当 $Z$ 来自例外来源时不需要它本身是总关联的解消。

因 $g:Z_S\to A$ 适当，在紧支撑上得到
$$
 g^*\theta=0\quad\text{于 }H_c^a(Z_S,\Omega_{Z_S}^a).
$$
延零后与 $\eta$ 配对即得 (5) 对 (6) 的每一项成立。这证明 (3)。

本证明没有先把边界类只看成环境类，再尝试沿更小的支集递归。对每一份仍然支撑在关联中的来源都构造了独立的紧支撑测试。整个参数维数允许 (2) 同时消掉全部正底次数，降到一条曲线时通常不再有这个选择。
