# 高奇次对称幂可在中间两档直接测，不必经过椭圆面的一次检验

回到实际代数实现。这组工作手证使用 [Arapura《Hodge cycles and the Leray filtration》§2](https://arxiv.org/pdf/2103.05038#page=9) 的对数 Higgs 复形、Katz–Oda 连接及其严格性。区别在于以下直接计算 $p\ge2$ 的两档内部连接，允许原椭圆曲线一次系统的 $\kappa_1$ 有任意大的核。下两页把结果用于任意多份同底自积，包括有非零 Mordell–Weil 秩的有理椭圆面。

## 一　条件只看一个方向上的相对零集

取一份光滑复代数参数曲线 $\Lambda$，光滑射影曲线族 $Y\to\Lambda$，相对有限平展除子 $S\subset Y$，$U=Y-S$。在 $U$ 有非等常椭圆族 $f$，每个 $Y_t$ 上的奇异纤维为半稳定乘法型且恰在 $S_t$。在需要处缩小参数曲线使这些数据的拓扑型局部常值。记 $L=R^1 f_*\mathbb Q$。其规范延拓的 Hodge 线为 $M$，另一分次为 $M^{-1}$，绝对 Higgs 场记作
$$
       M\longrightarrow M^{-1}\otimes\Omega^1_Y(\log S).
$$
对固定 $t$，相对部分 $\varphi$ 在 $Y_t$ 不恒零，零概形为 $R$。假定在某一 $t$ 上，

* $R$ 不碰 $S_t$；
* 在 $R$ 每个点，绝对 Higgs 场取值非零。

第二项在相对零点等价于沿任一非零参数方向的提升给出非零值，不依赖提升。重零点只检查其约化点。若 $R$ 空则条件自动满足。

**手证。** 对每个 $p\ge2$，在该参数点，
$$
 \kappa_p:\operatorname{Gr}_F^p H^1(U_t,\operatorname{Sym}^{2p-1} L)
     \longrightarrow
 \operatorname{Gr}_F^{p-1} H^1(U_t,\operatorname{Sym}^{2p-1} L)\otimes\Omega^1_{\Lambda,t}
\tag{1}
$$
是同构。两侧维数均为 $\operatorname{length}R$。更一般，若容许绝对场在 $R$ 上有零，每一点 $z$ 的核维数恰为
$$
               \min\{\operatorname{ord}_z\varphi,
                                 \operatorname{ord}_z\psi\},
\tag{2}
$$
各点相加，其中 $\psi$ 为任一局部参数分量。

## 二　两个复形都只有一层，连接是局部乘法

按 [Arapura，(2.1)–(2.4)、(2.11)](https://arxiv.org/pdf/2103.05038#page=9)，设 $\Omega=\Omega^1_{Y_t}(\log S_t)$，省写 $M$ 的限制。相对对数 de Rham 复形取相应 Hodge 分次后分别为
$$
       [M \xrightarrow{p\varphi} M^{-1}\otimes\Omega],\qquad
       [M^{-1}\xrightarrow{(p-1)\varphi}M^{-3}\otimes\Omega]
\tag{3}
$$
均放在零、一次。在 $\operatorname{Sym}^{2p-1}$ 中，第一指标 $j$ 的线是 $M^{2j-2p+1}$，按单项式基其 Higgs 微分乘 $j$；半稳定确保取对称幂保持零留数特征值的 Deligne 延拓。上述文中的严格性把超上同调给为 (1) 两侧，且对数绝对复形按参数形式过滤的连接即给 (1)。

两枚微分均为单射，余核为 $R$ 上各一份可逆层。因此超上同调一次就是各余核的全截面。尤其连接可在每点限制计算，因为限制到这些局部环后取余核已识别出全部目标。

在 $z$ 处取相对坐标 $x$，参数坐标 $t$，标记 $M$ 后绝对场写作 $\varphi\,dx+\psi\,dt$。把第一余核一枚元以 $f(x)\,dx$ 提起。其绝对 Higgs 微分的参数项为
$$
                        (p-1)\psi f\,dt\wedge dx .
$$
故连接是在模 $\varphi$ 的环上乘以 $\pm(p-1)\psi$。这里没有对 $f$ 求导项，因已在 Hodge 分次上。改变提升只添 $\varphi$ 的倍数。$p-1\ne0$，得到 (2) 及当 $\psi$ 为单位时的同构。若 $p=1$，第二份复形只有零次，因而这一步完全不能照搬。

## 三　排除一般参数的额外有理类

由 [Arapura 引理 2.3](https://arxiv.org/pdf/2103.05038#page=12)，对很一般参数同时有
$$
 \operatorname{Hdg}\big(H^1(U_t,\operatorname{Sym}^{2p-1}L)(p)\big)=0
                                      \qquad(p\ge2).
\tag{4}
$$
亦可直接验证。最低权为 $2p$，在其上非零有理 $(p,p)$ 向量的第 $p$ 分次非零。若某一平行向量在开盘上一直保此型，它的分次会被 (1) 杀掉。参数曲线连通，单射条件在稠密开部成立，故任何非零有理向量的型别保持集在局部至多离散。用可数坐标盘、可数有理向量与所有 $p$，得到 (4)。
