# 04　隐藏二进分量计数（待独审草稿）

此处改设 $\bar\delta\notin\bar N$，仍取 $\operatorname{End}_{\rm Hdg}(T_\mathbb Q)=\mathbb Q$，$\rho=\mathrm{rk}\,N$、$s=23-\rho$。本篇采用主线隐藏支的判据，不把 [02](./02-index.md) 的假设用于这一支。

设 $2^e\Vert m$，$e\ge1$。在 $\bar L/\bar N$ 的 $2^s-1$ 枚非零方向中，恰一枚在 $T$ 上读数全偶。确实本原性给 $b/2\in L^\vee+N_\mathbb Q$，故 $\bar b\in\bar N+\mathbb F_2\bar\delta$。反向显然。此隐藏方向可取 $b=\delta+2v$。记 $M=m/2$，$d=b/2$、$P=Q(d)+5/4$。

$e=1$ 时只有一枚隐藏方向，二进霍奇指数为二。$e\ge2$ 时，采用以下输入判据。相对 $M^2$ 的二进指数额外乘二，当且仅当
$$
P\equiv1\bmod2,\qquad(d,n)\equiv Q(n)\pmod2\quad(n\in N).
\tag{1}
$$
其中 $aM/2-5(aM/2)^2$ 恒偶。隐藏方向的模四提升由 $\bar v\in\bar L/\bar N$ 双射标记，因为 $N\cap2L=2N$。

$\bar N$ 是 $\bar\Lambda$ 中某个 $\rho$ 维子空间 $J$ 上的图，写作 $\{z+\chi(z)\bar\delta:z\in J\}$。令 $v=w+k\delta$，$w\in\Lambda$。直接展开得
$$
 P=1+Q(w)-k(k+1),\qquad (d,n)-Q(n)\equiv(w,z)-Q(z)\pmod2
$$
其中 $n$ 在 $\bar\Lambda$ 上投影为 $z$。所以 (1) 正好等价于 $\bar w+J$ 每一点的二次值均为零。

若 $J$ 在双线性型下不全迷向，(1) 无解。若它全迷向，则 $\rho\le11$，且 $Q|_J$ 为线性函数。令
$$
 U=\{w\in\bar\Lambda:(w,z)=Q(z)\ (\forall z\in J)\}.
$$
因非退化性，$|U|=2^{22-\rho}$。由 [03 第二节](./03-count.md) 的分裂和式，平移 $w$ 可得
$$
\sum_{w\in U}(-1)^{Q(w)}
=2^{-\rho}\sum_{z\in J}(-1)^{Q(z)}
   \sum_{w\in\bar\Lambda}(-1)^{Q(w)+(w,z)}
=2^{11}.
$$
故 $U$ 中零点数为 $2^{21-\rho}+2^{10}$。计入 $k$ 的两个选择及模去 $\bar N$ 的 $2^\rho$ 个平移，在固定隐藏方向的 $2^s$ 枚模四提升中，恰有
$$
 B_{\rm hid}=2^{22-2\rho}+2^{11-\rho}
$$
枚满足 (1)。若 $J$ 不全迷向，约定 $B_{\rm hid}=0$。当 $e\ge2$ 时，隐藏方向共 $2^{(e-1)s}$ 枚。其中 $2^{(e-2)s}B_{\rm hid}$ 枚对应二进指数 $2^{2e-1}$，其余为 $2^{2e-2}$。其余非隐藏方向的数目为 $(2^s-2)2^{(e-1)s}$。这只计算二进分量。

每个 $1\le\rho\le11$ 可先取 $u=e_1+5f_1\in\Lambda$，平方十，可除度一。模二补 $\bar u$ 成双线性全迷向空间 $J$，模五补 $u$ 成同维全迷向空间。按 03 第四节同步提升，添加十倍大整数的独立负定方向并饱和。所得 $N$ 二进约化为 $J$、不含 $\bar\delta$，五进约化仍全迷向。对应周期的射影性和内自同态条件由同一论证给出。此项构造和计数尚未独立复核。
