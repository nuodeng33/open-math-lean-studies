# 双数整层上平方为零的任何算子都只读出复代数方向

沿主册 1331，$X$ 光滑连通复射影，$R$ 是 $X[t]/t^2$ 上实际丛，$U$ 是 $R$ 的自同态，$E=R/tR$，$n=U\bmod t$。本页不要求 $n$ 的秩恒定，允许任意多的长一块和长二块在任意闭集上发生跳变。

**工作定理，待独审。** 若
$$
                       U^2=0\quad\text{于整个双数层},
$$
则 $[t]C_p(R,U)\in A^p_\mathbb C(X)$。反向精确取遍这份空间，只用 $U=tH$ 即可。这给整层平方零的完整像。与仅要求 $n^2=0$ 的主册 1332 不同。贝蒂有理时用下列余核上的普通陈特征表直接取回有理循环。

## 一　让泛核成为丛，不要求像成为子丛

对 $n$ 的泛核在 Grassmann 丛中取图闭包，再作射影解消 $\pi:Y\to X$。普通沿底的迹与拉回相容。若在 $Y$ 上得到代数表达，推前由次数一给出 $X$ 上的表达。以下沿用 $E,R,U,n$ 记拉回，并在 $Y$ 上计算。有子丛 $K\subset E$，在稠密开部是 $\ker n$。全局有 $nK=0,\ \operatorname{im}n\subset K$，因丛箭头的等式可在稠密开部检验。置 $L=E/K$，则
$$
         n:E\twoheadrightarrow L\xrightarrow{f}K\hookrightarrow E.
$$
$f$ 是**层单射**，因为泛点单且 $L$ 无扭。定义 $H=\operatorname{coker} f$，允许非局部自由及扭。

## 二　用一份两项复形收集全变形

取光滑分裂 $E=K\oplus L$ 和光滑的双数识别 $R=E[t]/t^2$。将 Dolbeault 结构和自同态写为
$$
 \bar\partial_R=\bar\partial_E+t\beta,\qquad
 \bar\partial_E=\begin{pmatrix}\bar\partial_K&\rho\\0&\bar\partial_L\end{pmatrix},
 \qquad n=\begin{pmatrix}0&f\\0&0\end{pmatrix},\qquad U=n+tT .
$$
$t$ 次平方关系 $nT+Tn=0$ 给 $T_{21}=0$，因为 $f T_{21}=0$ 且 $f$ 泛单。写
$$
          A=T_{11},\quad B=T_{22},\quad\gamma=\beta_{21}.
$$
由同一关系、全纯性与可积性分别有
$$
       Af+f B=0,\qquad
       \bar\partial A=f\gamma,\quad \bar\partial B=-\gamma f,\qquad
       \bar\partial\gamma=0.                                       \tag{1}
$$
因 $T$ 上三角，$\rho$ 不污染两个对角方程。

在两项消解 $D^\bullet=[L\xrightarrow f K]$ 上，令 $L$ 位于 $-1$，$K$ 位于零，排列次序仍为 $K,L$。取 Dolbeault 总复形的零次矩阵
$$
                     h=\begin{pmatrix}A&0\\\gamma&-B\end{pmatrix}.
$$
微分形式写在层箭头左侧，乘法按层箭头的次数经过后一枚形式时加 Koszul 符号。由 (1)，$h$ 与 $\bar\partial+f$ 分次交换。特别 $[f,\gamma]$ 对角两项为 $-f\gamma,-\gamma f$。故 $h$ 给出 $H$ 的一枚真正全纯自同态，由 GAGA 也为代数箭头。

## 三　核对迹，含秩跳处的贡献

令 $\nabla$ 为 $K,L$ 各自 Chern 联络的 $(1,0)$ 部分直和，$F=[\nabla,\bar\partial_E]$ 为上三角矩阵，记其对角为 $F_K,F_L$。有 $\nabla^2=0,\ [\nabla,F]=0$。各 Atiyah 代表的统一常数与号在等式两边同时使用。采用 [Lepri–Manetti 第 2 节的总复形联络](https://iris.uniroma1.it/bitstream/11573/1555699/2/Lepri_postprint_Connections_2021.pdf#page=5)，$R$ 的代表为 $F+t[\nabla,\beta]$，两项消解的代表为
$$
          [\nabla,\bar\partial+f]=
                     \begin{pmatrix}F_K&\nabla f\\0&F_L\end{pmatrix}.
$$
第一份计算沿原簇微分，第二份在光滑 $Y$ 上计算。对 $p!$ 倍的读数，直接展开得
$$
 \operatorname{Tr}(A F_K^p)+\operatorname{Tr}(B F_L^p)
       +\sum_{i+j=p-1}\operatorname{Tr}
                     (nF^i[\nabla,\beta]F^j).
$$
和式中的每项模 $\partial$ 恰当式等于
$$
 -\operatorname{Tr}\big((\nabla f) F_L^i\gamma F_K^j\big)
          =\operatorname{Tr}\big(\gamma F_K^j(\nabla f) F_L^i\big),
$$
由 $[\nabla,F]=0$ 和循环换位的奇形式符号得到。另一方面
$$
   \operatorname{Str}\left(
         h [\nabla,\bar\partial+f]^p\right)
       =\operatorname{Tr}(A F_K^p)+\operatorname{Tr}(B F_L^p)
             +\sum_{i+j=p-1}
               \operatorname{Tr}\big(\gamma F_K^j(\nabla f)F_L^i\big).
$$
末项的正号来自两次负号。$\gamma$ 的层箭头次数为 $-1$，经过 $\nabla f$ 的一形式产生负号，$L$ 位置取超迹再生负号。两个完整表达式均为 $\bar\partial$ 闭，后者因 $h$ 与 Atiyah 代表均为总闭，且超迹消去内部交换子。它们的差是 $\partial$ 恰当。因此用紧 Kähler 上的 $\partial\bar\partial$ 引理得二者定义同一 Dolbeault 类。由此
$$
                     [t]C_p(R,U)=C_p(H,h).                         \tag{2}
$$
这一步用 $H$ 的两项消解，未把它在泛点上平凡的任何扭分量省略。

## 四　取回普通循环

对任一光滑射影簇上的相干层 $J$ 及其自同态 $g$，插入迹等于广义特征层的陈特征加权和。可将 1331 的节点证明直接用于幂零部分 $g_0$。确实 $J$ 有带 $g_0$ 作用的有限局部自由消解。先以一份充分负线丛的直和满射到 $J$，再张一份 $\mathbb C[u]/u^a$，让 $u$ 在目标作用为 $g_0$，其中 $g_0^a=0$。逐核重复，底光滑使最终核在底上局部自由。于是各项的箭头均真幂零，按 1331 的一次项加求和。超迹公式与交错和相等，因为插入箭头取严格链映射，Atiyah 中只有对角项能贡献超迹。另一方面 $1+s g_0$ 在 $J[s]$ 上按各像层过滤，分次皆恒等，故 $K_1$ 类为零。此即幂零部分的插入迹为零。

因此把拉回前的记号加上 $X$，有
$$
          [t]C_p(R_X,U_X)
                =\sum_\alpha \alpha\,\pi_*\operatorname{ch}_p(H_\alpha).
$$
$H_\alpha$ 为 $h$ 在 $H$ 上的广义特征子层。反向取 $U=tH'$，用广义特征分解及直和即得复代数张成。对贝蒂有理输入可在所列有限表上解有理方程。

特别在 $n$ 处处只有长二块时，$f$ 是同构，$H=0$，读数严格为零。若只在泛点全为长二块，$H$ 可非零，扭支撑上的陈特征正是潜在的贡献。
