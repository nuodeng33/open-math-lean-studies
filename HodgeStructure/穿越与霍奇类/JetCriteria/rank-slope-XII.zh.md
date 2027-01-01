# 哪些位置必须出现两枚截面

沿 [XI](./rank-slope-XI.zh.md)，$p\ge2$，$b=\dim X$。取 $F$ 为整个第 $m$ 层上的实际丛，$[F_1]=d$。设
$$
 T=\{(x,L)\in X\times\widehat E : h_1(x,L)\ge2\},
                       \qquad T_X=\operatorname{pr}_X(T).
$$
均为闭集。若某个 $D_j(F)$ 不在 XI 的 $A^p_{\rm lin}(X)$ 中，则
$$
                       \boxed{\ \operatorname{codim}_X T_X\le2.\ }   \tag{1}
$$
特别 $T_X$ 非空。另有两个加强。

* 若无一根椭圆纤维半稳定，则只要有某个 $D_j(F)\ne0$，就有 $\operatorname{codim}_{X\times\widehat E}T\le2$。
* 若每根约化椭圆纤维都是同一条固定零度线丛的逐次延拓，则只要有某个 $D_j(F)\ne0$，就有 $\operatorname{codim}_{X}T_X\le1$。

这些推论允许约化层的同构型和 Jordan 型在任意闭集跳跃。对双平面二十一次积的完整交替符号输入，任一非零系数均适用 (1)，并且在第二种加强的情形下，出问题的底点至少填满一张除子。

## 一　全不半稳定的分支

假设 $T$ 在 $Y=X\times\widehat E$ 中余维至少三，允许空集。按 X 页，$K_1$ 用等秩丛间一个箭头表示。因全不半稳定，在 $Y-T$ 上箭头恰亏秩一。记其核为 $A$，余核为 $C$。$A$ 是线丛。事实上它是光滑底上秩一的二阶协同模（second syzygy），满足反身性，光滑局部环上秩一反身模为自由模。也可直接在 $Y-T$ 上将核线丛延过余维二，再用 Hartogs 检验核等式。

因此 $C$ 的局部投射维至多二。它无挠，因为任何正余维的关联点只能落在 $T$ 内，而余维至少三的局部环上该模深度至少一。令 $B=C^{**}$，则 $B$ 是线丛，$Q=B/C$ 支撑在 $T$。由行列式
$$
       B=A\otimes\operatorname{pr}_{\widehat E}^*
                                     \mathcal O_{\widehat E}(d\cdot0).
$$
且
$$
             \operatorname{ch}(Q)=d [X\times\{0\}]
                                     (\operatorname{ch}(A)-1).
$$
左边余维二项为零，故 $A|_{X\times\{0\}}$ 的有理第一陈类为零。于是整个右边为零。非零相干层最小余维的陈特征是正重数支撑循环，和丰沛类适当幂的交严格正。故 $Q=0$，$C$ 是线丛。此时箭头处处恰亏秩一，按 X 页全部 $D_j$ 为零。这证明第一种加强。

## 二　有一根半稳定的分支

由 III 全部半稳定。$K$ 是固定有限除子 $X\times Z$ 上的实际层，推到 $X_m$ 为局部自由。假设 $\operatorname{codim}_X T_X\ge3$。记 $U=X-T_X$。由 XI，在 $U\times Z$ 上 $K$ 是线丛。每个谱点对应的 Artin 代数为 $C_i$。限制映射
$$
             \operatorname{Pic}(X\times\operatorname{Spec}C_i)
                \longrightarrow\operatorname{Pic}(U\times\operatorname{Spec}C_i)
$$
是同构。

约化的 Picard 群只需余维二的光滑延拓。将单位层分为约化拉回及一加极大理想，用对数，另一个部分只需
$H^1(X,\mathcal O_X)\simeq H^1(U,\mathcal O_U)$。此式由余维至少三的局部上同调消失即得。

将延拓来的线丛与 $K$ 同时推到 $X$，两边都是丛。在 $U$ 上给出的同构和逆由 Hartogs 唯一延到全体，且与每个 $C_i$ 的作用保持交换，因为这些等式在稠密开上成立。因此 $K$ 本身就是线丛，$T$ 必为空。由 XI 得 (1)。

## 三　只有一个闭谱点时，余维二的孤立缺口也不行

最后假设约化纤维全为同一标签 $L$ 的逐次延拓，且 $\operatorname{codim}_XT_X\ge2$。取 $K_1$ 推到 $X$ 的秩 $d$ 丛 $P$，相应局部参数作用为幂零 $N$。限制 $F_1$ 到归一化椭圆原点就是 $P$，故 $[P]=d$。在 $X-T_X$ 上，$N$ 是单条长 $d$ 链。记
$$
            P_i=\ker N^i,\quad A=P_1,\quad
            Q_i=P_i/P_{i-1}\qquad(1\le i\le d).
$$
$A$ 仍为秩一核线丛。由 $N^{i-1}$ 得 $Q_i\hookrightarrow A$，在 $X-T_X$ 上为同构。记余核为 $B_i$，则
$$
          d\,\operatorname{ch}(A)=d+\sum_i \operatorname{ch}(B_i).
$$

各 $B_i$ 支撑余维至少二，所以 $c_1(A)=0$ 于有理上同调。于是右边的总余量为零，按最小支撑余维与正重数，全部 $B_i$ 均零。因此 $Q_i$ 都是同一线丛，$P_i$ 都是子丛，$N^{i-1}$ 在相应商上处处满秩。特别 $T_X$ 为空。由 XI 的单标签公式，所有 $D_j$ 都是 $\operatorname{ch}_p(A)$ 的倍数，故为零。注意这最后一步没有把所有点上单链直接等同于整张 $X$ 上存在全纯 Jordan 基。
