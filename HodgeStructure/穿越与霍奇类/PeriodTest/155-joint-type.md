# 共同的厚层模类型如何给出原簇上的实际陈特征表

工作手证。$X$ 光滑连通复射影，$p\ge1$，$A=\mathbb C[t]/t^m$，$P$ 是 $X_A$ 上的实际丛，$N$ 是任意全局自同态。取沿 $X$ 的插入迹
$$
 C_p(P,N)=\frac1{p!}\operatorname{tr}_A\big(N\operatorname{At}_X(P)^p\big)
                 \in H^p(X,\Omega_X^p)\otimes A .
$$
按普通陈特征的约定使用同一个比较常数。记 $T$ 为乘 $t$。在 $x$ 处记 $P_x$ 为整份厚层纤维，即把 $X$ 限到 $x$ 而保留 $A$。视为 $A[Y]$ 模，$Y$ 作用为 $N_x$。

**工作定理。** 设有非空 Zariski 开集 $U\subset X$，使每个闭点 $x\in U$ 的厚层模共同同构于
$$
                 M=\bigoplus_i Q_i\otimes_\mathbb C\mathbb C^{s_i}
$$
且 $\operatorname{codim}_X(X\setminus U)>p$。取 $Q_i$ 两两非同构的非零不可分解模。它们都是 $A$ 自由模。记 $Y$ 在 $Q_i$ 上的作用为 $N_i$。则在 $U$ 上有秩 $s_i$ 的真实代数丛 $W_i$，任取它们在 $X$ 上的相干延拓 $\widetilde W_i$，都有
$$
 \boxed{\quad
     C_p(P,N)=\sum_i\operatorname{tr}_A(N_i)\operatorname{ch}_p(\widetilde W_i).
 \quad}                                                               \tag{1}
$$
特别每个系数都在代数类的复张成内，贝蒂有理的系数可直接在这张有限表上解有理方程。无须约化丛在 $X$ 上半稳定，也无须这组纤维同构能在 $X$ 上同时选定。

## 一　从纤维同构得到代数丛

在 $U$ 上考虑 $\operatorname{Hom}_{A[Y]}(M,P)$。它是普通丛映射的核，由两枚交换方程得到。核维数在所有闭点恒等于 $\dim_\mathbb C\mathcal E$，其中 $\mathcal E=\operatorname{End}_{A[Y]}M$。因底约化，这个核是丛且与换底相容。每个点取一份模同构，局部延拓为核截面，行列式非零是开条件。这就得到代数局部同构，过渡群为 $G=\mathcal E^\times$。

不可分解直和按有限长模的 Krull–Schmidt 分解。$Q_i$ 为有限自由 $A$ 模的直和项，局部环上必自由。记 $J=\operatorname{rad}\mathcal E$，则
$$
          \mathcal E/J=\prod_i M_{s_i}(\mathbb C),\qquad J^h=0
$$
对某个 $h$ 成立。具体地，各 $\operatorname{End}Q_i$ 是局部环，剩余除环有限维且底代数闭，故为 $\mathbb C$。不同类型间的往返复合若为同构便产生直和项，因而全落在根基中。逐块取剩余值即上述商。可参看 [Krause 的有限长模与根基说明](https://www.math.uni-bielefeld.de/~hkrause/krs.pdf)。商有显式截面，让各矩阵只作用在重数空间上。把过渡函数投到该商的可逆元得到 $W_i$。相干延拓存在，且 $X$ 光滑射影，可用有限局部自由解消求 $\operatorname{ch}_p$。

## 二　开集上先保留过滤再取普通上同调

在 $U$ 的解析流形上用上述全纯局部框架的平凡联络作光滑单位分解，得一份 $G$ 联络。局部联络矩阵为 $\mathcal E$ 值的 $(1,0)$ 形式，$(0,1)$ 部分是原全纯结构，$T,N$ 均平行。曲率 $F$ 无 $(0,2)$ 部分。故
$$
       \theta_U=\operatorname{tr}_A(NF^p)/p!
$$
是闭的光滑形式，次数 $2p$，全纯次数至少 $p$。这里及下文为比较陈特征省略统一常数。其 $(p,p)$ 部分在 Dolbeault 上正给 $C_p(P,N)|_U$，因为 $(1,1)$ 曲率代表沿原簇的 Atiyah 类。

在普通 de Rham 上，这个类等于 $\sum_i\operatorname{tr}_A(N_i)\operatorname{ch}_p(W_i)$。确实，平滑地可把 $G$ 过渡函数改成只作用在重数空间上。若过渡函数已模 $J^k$ 具有此形，其误差模 $J^{k+1}$ 是取值于 $J^k/J^{k+1}$ 所关联光滑向量丛的加法余圈。该层细，故作一组 $1+J^k$ 规范变换可消去此误差。有限归纳后，直接取各 $W_i$ 的 Chern 联络直和。两份 $G$ 联络的直线插值沿途保持 $N$ 平行，Bianchi 恒等式给
$$
 \frac d{ds}\operatorname{tr}_A(NF_s^p)
     =p\,d\operatorname{tr}_A(N\dot A_sF_s^{p-1}) .
$$
这里 $\dot A_s$ 是联络变化。式子只用 $A$ 交换、矩阵迹的循环性和 $\mathcal E$ 与 $N$ 交换，故允许非约化的 $A$。这也是[陈–韦伊换联络公式](https://www.math.uni-hamburg.de/home/belgun/chern-weil.pdf#page=8)的直接计算。后一份联络为张量直和，故其迹正是所列的表。

## 三　坏集余维只须大于 $p$

还要证明开集上的普通上同调等式真的给出原簇上的 (1)。在非紧的 $U$ 上，不能把普通 de Rham 等式直接当作 Dolbeault 等式。

记 $F^a\Omega^\bullet=\Omega^{\ge a}$ 为解析全纯 de Rham 复形按形式次数的截断，并保留原位置。这里只用这一截断的超上同调，未将其在开集上的像等同于 Deligne 的 Hodge 过滤。记 $Z=X\setminus U$，$c=\operatorname{codim}_X Z$。有两条局部消失
$$
 H_Z^i(X,\Omega^r)=0 \quad (i<c),\qquad
 H_Z^i(X,\mathbb C)=0 \quad (i<2c).
$$
逐次删去奇异层和分量交，按支撑的长正合列只需光滑闭层。设局部余维 $c'\ge c$。第一式在多圆盘内用 $z_i\ne0$、$1\le i\le c'$ 覆盖光滑层的补集。交集是 Stein，增广 Čech 复形按 Laurent 级数负幂坐标集 $I$ 分成有限份，负幂集合恰为 $I$ 的级数仅在指标集包含 $I$ 时出现。在其余坐标上取没有负幂的级数即给跨零延拓。若 $I$ 不满，沿一个不在 $I$ 中的坐标收缩即得正合。$I$ 全满时最早只在支撑次数 $c'$ 出现。第二式用法向实球的相对上同调。这些局部计算经局部到整体谱序列即得上述消失。

在 $X$ 上取代表 $C_p(P,N)$ 的谐和 $(p,p)$ 形式 $\theta_X$，其为闭形式。于是
$$
    [\theta_U]-[\theta_X]|_U\in \mathbb H^{2p}(U,F^p\Omega^\bullet)
$$
在 $H^p(U,\Omega^p)$ 中为零，故来自 $\mathbb H^{2p}(U,F^{p+1}\Omega^\bullet)$。后者的元素都可提升到 $X$，因为
$$
   \mathbb H_Z^{2p+1}(X,F^{p+1}\Omega^\bullet)=0
$$
由 $c+(p+1)>2p+1$。取一份提升加到 $[\theta_X]$ 上，得 $\theta'_X$。它在 $H^p(X,\Omega_X^p)$ 给出的仍是同一个类，且在 $U$ 上给出 $[\theta_U]$。

把 $\theta'_X$ 与 (1) 的右侧先在普通 de Rham 上比较。两者在 $U$ 上相同。因 $2p<2c$，上述第二条局部消失给出普通上同调限制的单射，故在 $X$ 上也相同。最后在紧 Kähler 的 $X$ 上投往 $(p,p)$，加上的 $F^{p+1}$ 项被杀掉，得到 (1)。若 $Z$ 为空，直接在 $X$ 上作第二节的比较及最后投影即可。

因此任何超出代数张成的读数都强迫联合模类型在余维至多 $p$ 处已经失效，或者在任一非空开集上都不恒定。单独的 $T$、单独的 $N$ 以至二元标量多项式的秩都可能永远不动，故这里必须保留联合模。
