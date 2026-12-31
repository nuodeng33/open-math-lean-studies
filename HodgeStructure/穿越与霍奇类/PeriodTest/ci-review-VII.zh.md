# 非约化完全交的独立复核 VII　少一份方程时的代数实现和反向

沿用 V、VI，$\dim X=2n$，支撑集 $B=X\cap Z$。这里只用 $B$ 的约化结构。取其各不可约分量的射影解消 $\widetilde B_j$，合成 $f_j:\widetilde B_j\to X$，记 $t_j=\dim\widetilde B_j$。

## 一　纯支撑来自解消

有
$$
 \ker(H^{2n}(X,\mathbb Q)\to H^{2n}(X\setminus B,\mathbb Q))
 =
 \sum_j (f_j)_* H^{2(t_j-n)}(\widetilde B_j,\mathbb Q).
 \tag{1}
$$
用闭支撑的长正合列与庞加莱对偶，左端在同调上是 $H_{2n}(B)$ 的像。因 $B$ 射影，混合霍奇结构中能映入纯 $H_{2n}(X)$ 的部分只有权 $-2n$，且此部分由解消的同调满射。这也可把射影簇上同调的最高纯商是到解消的像这条标准结论对偶化得到，见 [Voisin，定理 3](https://webusers.imj-prg.fr/~claire.voisin/Articlesweb/voisinhodge.pdf#page=15)。各解消再用光滑射影对偶就得 (1)。按 $2n-t_j$ 作相应 Tate 扭转后，右端到左端是可极化纯有理霍奇结构的满射，故可分裂。于是若左端所取为有理 $(n,n)$ 类，右端原像可以选成各自的有理 $(t_j-n,t_j-n)$ 类。

若 $c=m$，则 $t_j\le n$。只有维数 $n$ 的分量参与，其正是 $Z$ 中包含于 $X$ 的分量。去环境幂得到 III。若 $c=m-1$，则 $t_j\le n+1$。维数 $n+1$ 的原像由解消上的有理除子类实现，维数 $n$ 的原像由基本类实现。由 V、VI 现已得到 $\lambda$ 的实际代数循环。这对所有非约化结构与奇点成立。

更一般地，若 $Z$ 没有分量在 $X$ 内，则 $t_j\le2n-c$。只要 $c\ge m-2=n-1$，仍有 $t_j\le n+1$。若再降低所需方程数，则 (1) 清楚地给出还需要哪些更低维的霍奇问题。即使只有一个 $Q_i$，$d>a_i$ 使 $Z$ 不可能含 $X$，且 $X$ 不可约，所以 $B$ 在 $X$ 中是正余维。这时维数归纳只会用到比 $X$ 低的簇，但没有保证这一份方程总存在。

## 二　反向不依赖解消本身的霍奇猜想

现在只假定 V 的 (2)。由 (1) 及纯型分裂，
$$
              \lambda=a h^n+\sum_j(f_j)_*\gamma_j,
$$
其中 $\gamma_j$ 为有理 $(t_j-n,t_j-n)$ 类。取任意有限多 $H_i\in J_d$，则 $X_t=V(F+\sum t_iH_i)$ 在原点附近光滑，且这些**同一张** $\widetilde B_j$ 仍映入每个 $X_t$。由常值解消到相对族的图及其 Gysin 推前，上式在邻域中平坦且保持霍奇型。此处 $\gamma_j$ 本身无须已知代数。

当 $s\ge d$ 时，对 $P\in S_{s-d}$，极阶 $m-1$ 的周期在这个线性子空间上恒为零。取 $r+1$ 次导数，得到 $M_r(PH_1\cdots H_{r+1})=0$。任一 $J^{r+1}_{s+rd}$ 中的单项式乘生成元都可先给各个 $Q_i$ 补到 $d$ 再留 $s-d$，所以 (1) 对所有 $r$ 均成立。反向证毕。

因此对于 $s\ge d$、$a_*<d$，V 的有限阶检验等价于 (2)，也等价于原平坦类在全部线性方向 $J_d$ 上保持霍奇型。不能把后一结论中的线性空间擅自替换为与它相切的一张非线性参数子流形。

## 三　一个可直接使用的二阶情形

取 $c=m-1=n$ 个独立一次式 $Q_i$。此时 $Z=\Lambda\simeq\mathbb P^{n+1}$，$\delta=0,\ a_*=1$，所以 $R_c=1$。$X$ 不含整张 $\Lambda$，否则 $F=\sum Q_i H_i$，$n$ 份正次数 $H_i$ 在 $\mathbb P^{n+1}$ 上有公共零点，导致 $X$ 奇异。设
$$
                     F|_\Lambda=\prod_\nu G_\nu^{b_\nu}
$$
为不同不可约因子的分解。那么对 $\lambda\ne0$、$s\ge d$，
$$
 \boxed{\quad
  L(J)=M(J^2)=0
       \quad\Longleftrightarrow\quad
  \lambda\in\sum_\nu\mathbb Q[V_\Lambda(G_\nu)]_{\rm prim}.
 \quad}
$$
特别，二阶检验迫使 $F|_\Lambda$ 有至少两个不同的不可约因子。即使固定的低次条件只有一次式，实际读出的分量次数仍可变化。没有任何 $m$ 条低次正则列作为输入。
