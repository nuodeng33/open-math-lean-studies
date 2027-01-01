# 严格不等号时整条参数直线都没有坏点

149–151 的同一个几何构造还给 148 的另一份独立短证。取 $N^a=0$ 于第 $m$ 层，$a\ge2,\ j\ge1,\ aj<m$。保留原来全部 $m$ 层，把 $P$ 忘到 $X$ 上的底丛。$T$ 表示乘 $z$。对每个 $a$ 次单位根，令
$$
                        F_\zeta=T^j-\zeta\lambda N .
$$
则在 $X\times\mathbf A^1_\lambda$ 上，每个 $k$ 枚因子的子积都处处有相同秩 $(m-jk)\operatorname{rk}P$，其中 $\operatorname{rk}P$ 指原厚层秩。以下证明不需要解消或为不同底点选相同的幂级数提升。

固定任一闭点，原丛在该点沿 $z$ 为秩 $q$ 自由模。将 $N$ 的矩阵任意提升到 $\widehat N$，其 $a$ 次方为 $z^m B$。在 $R=\mathbb C[\lambda][[z]]$ 上有
$$
       \prod_{\zeta^a=1}(z^j-\zeta\lambda\widehat N)
                        = z^{aj}(1-\lambda^a z^{m-aj}B).
$$
括号内在整个 $R$ 上可逆，因为 $m-aj>0$。记子积为 $A$，互补子积为 $C$。二者交换且 $CA R^q=z^{aj}R^q$，$C$ 单射，因为它与 $A$ 的复合为单射。因此乘 $C$ 给出
$$
               R^q/AR^q\ \hookrightarrow\ R^q/z^{aj}R^q .
$$
右端在 $\mathbb C[\lambda]$ 上有限自由，左边故也有限自由，并被 $z^{aj}$ 杀掉。因 $m>aj$，模掉 $z^m$ 不改变这个余核。于 $\lambda=0$ 计算，秩为 $jkq$。换到任一 $\lambda$ 余核维数都一样，得所需秩。在约化底上这些常秩给出真正的核像子丛。

现在取任意两根 $c,d$，在 $\mathcal M=\ker(F_cF_d)$ 上作 150 的两条反向正合列。由于上述计算，所用 $U$ 是**整个** $\mathbf A^1$。在零点，$\mathcal M_0=\ker T^{2j}$ 经乘 $z^{m-2j}$ 识别为 $P/z^{2j}P$，双数作用为 $z^j$。按 151 的同一读数有
$$
                 \rho_p(\mathcal F)=\pm(d-c)\, j e_j .
$$
149 的局部化中没有任何缺失点，全部 $K_1$ 项来自 $X$，故左边严格为零。这给 $e_j=0$。

在 $m=aj$ 时，括号 $1-\lambda^a B$ 可能真的有坏点。因而同一构造在此只保证复代数方向。135 的线性分解、146 的两项消解和 148 的逐格法均非这份证明的前提。
