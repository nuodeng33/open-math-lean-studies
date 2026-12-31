# 光滑截面的有限增厚上，绝对与相对微分分别留下什么

**范围。** 以下均为手证。$X/\mathbb C$ 光滑连通射影，$n=\dim X=2p$，$p\ge2$。取丰沛线丛 $L$、充分大的 $d$、光滑 $B\in|L^d|$，记 $I=\mathcal O_X(-B)$、$T=mB$，$m\ge2$。后面用 $m=2$ 即够。$d$ 的要求来自有限多固定向量丛的 Serre 消失。所有负扭转指数至少为 $d$，因而需要时可统一 $m$。记 $k=\mathbb C$ 或 $\mathbb Q$。

## 1　记号与比较

记 $D_k(Z)=R\Gamma(Z,\widehat{\mathrm{dR}}_{Z/k})$，帽号指 Hodge 完备的导出 de Rham 复形。$F^aD_k$ 取完备滤过中的复形，$D_k^{<a}$ 为商复形。$(Z,W)$ 表示限制到 $W$ 的同伦纤维。特别地，$H^n(F^pD_\mathbb C(T))$ 保留复形的上同调，不能先取到 $H^n(D_\mathbb C(T))$ 的像。

在包含 $\mathbb Q$ 的底上用自然的负循环分解
$$
 HN_0(Z/k)=\prod_{a\in\mathbb Z} H^{2a}(F^aD_k(Z)).
 \tag{1}
$$
所用分解可直接在仿射上构造。以单纯形多项式分解计算 Hochschild 混合复形，逐层用带 $1/j!$ 的 HKR 映射，第 $j$ 片的 Connes 算子对应外微分。取标准化全复形时各单纯形次数按非正上同调次数放置。负循环的 $u^i$ 项有 $i\ge0$，$u$ 次数为二。按 $a=j-i$ 重排，固定 $a$ 取 $j\ge\max(a,0)$ 的乘积，正给完备滤过 $F^a[2a]$。固定 $i$ 和总次数时 $j$ 只取有限多个值，故这里没有把无限直和当成无限乘积。可先对 $u$ 取有限商，再取逆极限。有限仿射覆盖上的下降及取相对纤维均保留分解。关于负循环滤过可对照 [Antieau 的定理 1.1](https://arxiv.org/abs/1808.05246)，这里的按片分裂使用特征零。

记 $\operatorname{ch}^-_{a,k}$ 为实际负循环 Chern 特征的该片。光滑射影复簇上，$H^{2a}(F^aD_\mathbb C)$ 单射到总上同调，$\operatorname{ch}^-_{a,\mathbb C}$ 为通常的 de Rham Chern 特征。为说明规范，忘记到 Hochschild 后是对象的迹，见 [Căldăraru 定理 4.5](https://arxiv.org/pdf/math/0308080#page=12)，对应 $H^a(\Omega^a)$ 的通常分量。不应对任意光滑原簇把忘记映射当单射。先对 Grassmann 簇与射影空间的积用其上同调集中于对角线，此处忘记到这一格为同构。任意向量丛大扭转后全局生成，故可由这类乘积上的通用商丛外张量负线丛拉回，结论由自然性成立。用 Betti 语言时统一采用 $\mathbb Q(a)$，即比较下的 $(2\pi i)^a$ 规范。

对相对项有
$$
 K_0(T,B)_\mathbb Q \ \xrightarrow{\sim}\ HN_0(T,B/\mathbb Q).
 \tag{2}
$$
这是完美复形的谱纤维取 $\pi_0$，并非把 $K_0$ 的核作为定义。用 [Cortiñas–Haesemeyer–Schlichting–Weibel 定理 2.9、4.3、4.5](https://arxiv.org/pdf/math/0502255#page=14) 的下降和 Goodwillie 比较，亦见 [Cortiñas–Weibel 定理 6.5.1](https://arxiv.org/pdf/0807.1811#page=17)。因此下文构造出右侧某一片上的元素时可以把其他片取零再求原像。反向排除只需自然性和绝对负循环 Chern 特征存在。

## 2　有限商的实际复形

对 $a\ge1$，定义 $G_{a,m,k}$ 在 $i=0,\ldots,a-1$ 次的项为
$$
 G^i_{a,m,k}=I^{m(a-i)}\Omega^i_{X/k}
$$
并使用外微分。它计算 $D_k^{<a}(X,mB)$，本文在写复形时可省略外面的 $R\Gamma$。确切地，$D_k^{<a}(mB)$ 由 $\Omega^i_{X/k}/I^{m(a-i)}\Omega^i_{X/k}$ 计算。

这个比较使用 Cartier 嵌入。对照 [Bhatt 的构造 4.7 与定理 4.10](https://arxiv.org/pdf/1207.6193#page=8)。单凭定理 4.10 的未滤过等价不够。有限滤过的第 $j$ 片本身是
$$
 \left[(I^m/I^{2m})^{\otimes j}
 \longrightarrow (I^m/I^{2m})^{\otimes(j-1)}\otimes\Omega^1_{X/k}|_T
 \longrightarrow\cdots\longrightarrow\Omega^j_{X/k}|_T\right].
$$
局部以 $f^m$ 生成 $I^m$，在除幂基底 $(f^m)^b/b!$ 下微分是楔乘 $d(f^m)$。这恰是二项余切复形 $[I^m/I^{2m}\to\Omega^1_{X/k}|_T]$ 的导出外幂移位 $[-j]$。比较在第零、一次片为自然映射，在上述基底逐次相乘即得全体片，故有限商的比较是等价。$X/\mathbb Q$ 的情形可先在有限生成子域上作光滑铺开并局部化，再取滤过余极限。每个有限商只涉及有限多余切外幂，和此余极限相交换。最后才对 $a$ 取完备极限。

忘记滤过，$D_k(mB)\to D_k(B)$ 为等价。确实两套有限商在各次数上的幂次系统余终等价。也可比较 $G_{a,m,k}\subseteq G_{a,1,k}$ 以及反向 截短映射 $G_{ma,1,k}\to G_{a,m,k}$，其中高于截至次数的项须在商映射中截去。这里的比较在 $\Omega^\bullet_{X/k}$ 的商系统上作。

令
$$
 C_{a,m,k}=G_{a,1,k}/G_{a,m,k},
 \qquad
 C^i_{a,m,k}=
 (I^{a-i}/I^{m(a-i)})\otimes\Omega^i_{X/k}.
$$
因而
$$
 F^aD_k(T,B)\simeq R\Gamma(C_{a,m,k})[-1].
 \tag{3}
$$

## 3　只有一次微分决定提升

对有限多个固定的 $\Omega^i_{X/\mathbb C}$，Serre 对偶和大正扭消失给
$H^s(X,I^b\Omega^i_{X/\mathbb C})=0$，只要 $s<n,b\ge1$。绝对形式有有限滤过，其片是相对形式张量常向量空间 $\Omega^j_{\mathbb C/\mathbb Q}$，结论不变。无限维常空间可用仿射覆盖的 Čech 复形换出。故各 $C^i$ 的上同调只在 $n-1$ 次可能非零。由 (3) 得
$$
 H^n(F^aD_k(T,B)) =
 \ker\!\left[
 H^{n-1}(X,I^a/I^{ma})
 \xrightarrow{d_k} H^{n-1}(X,C^1_{a,m,k})
 \right].
 \tag{4}
$$
$a=1$ 时右侧目标取零。绝对微分仅为 $\mathbb Q$ 线性。两种底的零次项相同，因此绝对相对群的第 $a$ 片到复数相对群的第 $a$ 片单射。此处的单射只针对 $(T,B)$。

对 $a\ge2$ 和 $d_{\mathbb C}\eta=0$，$d_{\mathbb Q}\eta$ 唯一落在
$$
 \Omega^1_{\mathbb C/\mathbb Q}\otimes_\mathbb C
 H^{n-1}(X,I^{a-1}/I^{m(a-1)}).
$$
用绝对形式中的底形式数过滤可见它还属于 $\Omega^1_{\mathbb C/\mathbb Q}\otimes H^n(F^{a-1}D_\mathbb C(T,B))$。相应的连接正是相对对的第一次算术微分。由 (4)，它为零已经充分，没有遗漏更高微分。第 2 份将计算当输入来自 $X$ 时此微分测的对象。
