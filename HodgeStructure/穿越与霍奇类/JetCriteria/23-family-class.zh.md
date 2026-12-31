# 从固定有限型族的负循环等式得到算术扩张

沿用[第 14 份](./14-unbounded-cost.zh.md)的射影空间乘积 $X$、非零本原整方向 $\alpha$ 与厚度 $m$。取数域 $k$，使原簇、铅笔、方向及给出它的整循环 $A$ 均在 $k$ 上定义。以下在选择铅笔时取一般 Lefschetz 铅笔，要求消失部分的几何单值像在辛群中开，见第 24 份。写 $f:Y_U\to U$ 为铅笔的光滑部分，$\pi:Y_U\to X$ 为投影。本例有 $H^{n-1}(X)=0$。

## 1　分母不会沿连通分层自由变化

给出定义在数域上的有限型参数族 $S\to U$，$\mathcal T_S$ 上有整虚类 $z$，其中 $\mathcal T_S$ 是 $m$ 倍截面族。引入一个可变的非零标量，考虑
$$
 \operatorname{ch}^-_{p,\mathbb C}(z_s)
        =\lambda_s\,\alpha|_{mB_t},\qquad t\text{ 为 }s\text{ 的像}.
 \tag{1}
$$
这是可构造条件，见[第 13 份](./13-zero-sets.zh.md)。在满足 (1) 的每个光滑不可约分层上，$\lambda$ 为常数。

确实，令 $K$ 为该层的复函数域。$z$ 在泛纤维的第 $p$ 片有相对 $\mathbb C$ 的绝对提升。按 $K/\mathbb C$ 的底微分数取第一次连接，给出
$$
 d\lambda\otimes\alpha|_{mB_t}=0
 \quad\text{于 }\Omega^1_{K/\mathbb C}\otimes_K
 H^n(F^{p-1}D_K(mB_t)).
$$
因为 $\alpha$ 来自常原簇，导数只作用于 $\lambda$。第 2 份式 (3) 在 $K$ 上仍适用，核为 $F^{m(p-1)}P$，而 $\alpha$ 是非零 $(p,p)$ 类且 $m(p-1)>p$。此处也可将这个非零性在一个抽象的复数模型中验证，或直接用代数的有限截断计算。故 $d\lambda=0$，即 $\lambda\in\mathbb C$。不要求 $z$ 在约化部分为零。下面仅取 $\lambda$ 为非零有理数的分层。所有有限次分层及几何不可约分解可在一个共同数域扩张上完成。

## 2　几何一次类

对支配 $U$ 的任一这样的光滑拟射影分层 $g:S\to U$，写 $Y_S=Y_U\times_U S$，$V=R^{n-1}f_*\mathbb Q(p)$。$Y_U$ 上 $\pi^*A$ 在纤维上同调平凡，因此总循环的第一次 Leray 类给
$$
 \kappa\in H^1(U,V).
$$
它非零。否则 $U$ 仿射迫使 $\pi^*\alpha$ 在 $Y_U$ 上为零，由[第 11 份](./11-pencil.zh.md)最后的边界论证得 $\alpha=0$。同样，$Y_S$ 上 $\operatorname{ch}_p(z|_{Y_S})$ 的纤维类为零，给 $\kappa_z\in H^1(S,g^*V)$。第一次分次在 $E_2^{1,n-1}$ 中自然取值，因为没有入射高阶微分。

我们有
$$
 \kappa_z=\lambda g^*\kappa . \tag{2}
$$
选一条支配 $U$ 的一般光滑曲线截面 $C\subset S$，使 $\pi_1(C)\to\pi_1(S)$ 满射，见 [Kollár 所述的拟射影 Lefschetz 定理](https://arxiv.org/abs/1403.2670)。若 $S$ 已是一条曲线则用它自身。去掉有限多个点仍保持满射。按第 11 份第 2 节在 $\mathbb C(C)$ 保留一份底形式，利用式 (1) 和 $H^{n-1}(X)=0$，得到 $\operatorname{ch}_p(z|_{Y_C})$ 的普通总上同调类与 $\lambda\pi_C^*\alpha$ 在缩小后的 $Y_C$ 上相同。于是两份一次类在 $C$ 上相同。一阶局部系数上同调由基本群计算，沿满射群同态的膨胀为单射，得到 (2)。

## 3　从几何到算术

取素数 $\ell$，令 $V_\ell=R^{n-1}f_*\mathbb Q_\ell(p)$。沿用代数循环 $A$ 与 $\operatorname{ch}_p(z|_{Y_S})$，用算术 étale 上同调的 Leray 滤过得到
$$
 \kappa_\ell\in H^1_{\rm et}(U,V_\ell),\qquad
 \kappa_{z,\ell}\in H^1_{\rm et}(S,g^*V_\ell).
$$
二者限制到几何底后，按比较同构满足 (2)。在本例奇次中间上同调整个是消失部分。由铅笔选择，几何单值像在辛群中开。支配态射 $g$ 的几何基本群像在目标基本群中有限指数，可取多截面再缩小到有限 étale 验证。因此
$H^0(S_{\bar k},g^*V_\ell)=0$。由 Hochschild–Serre 低次序列，一次类限制到几何底单射，于是
$$
 \boxed{\kappa_{z,\ell}=\lambda g^*\kappa_\ell}
 \tag{3}
$$
在算术底上也成立。若 $S$ 定义在有限扩域上，(3) 按该域读取。

若某个代数参数 $t$ 上有复点 $s$ 满足 (1) 且 $z_s|_{B_t}=0$ 于 $K_0(B_t)_\mathbb Q$，则同一个分层上可以选取 $t$ 上方的代数点 $s'$ 满足该有理等式。具体地先选清分母整数及虚类相等所需的有限份短正合列和同构，再连同点、丛及态射一起铺开到 $\overline{\mathbb Q}$ 上有限生成代数。缩小后精确性和所给同构保持，特化一个闭点即可。不要求清分母整数或 $s'$ 的域次数统一有界。

在 $s'$ 处循环的算术上同调类在某个有限扩域上为零，故其 Leray 一次类为零。由 (3) 及有限扩域上的限制、余限制复合为扩张次数，得到
$$
 \boxed{\quad t^*\kappa_\ell=0
      \quad\text{于 }H^1(k(t),V_{\ell,t}).\quad} \tag{4}
$$
这里使用的是带代数循环的算术类。没有把单个复点的 Betti 零值直接当成算术零值。
