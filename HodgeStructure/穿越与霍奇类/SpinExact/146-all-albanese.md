# 146　不规则度不必为零，任意极化族上也可以全阶反推

仍设 $(X,L)$ 是光滑连通复射影极化簇，$d\ge3$。本文补足[138](../SpinCycle/138-lifting.md)的任意不规则度情形，结论不再需要加一份椭圆因子。

给定凝聚层 F，取充分大的 n，取足够多的 M 使一般满射
$$
                 (L^{-n})^{\oplus M}\longrightarrow F
$$
存在。允许对源作小的零次线扭。可以让实际源 V 在整 $K_0(X)$ 中仍严格等于 $M L^{-n}$，行列式相同，而且对任意给定的 $(X,L)$ 的 Artin 极化变形，$T=\ker(V\to F)$ 能平坦延拓恰当 F 能平坦延拓。若原满射已有希望保留的开条件，例如[134](../SpinCycle/134-kernels.md)中的稳定性，则同时保留。

由[138 第一节](../SpinCycle/138-lifting.md)，只须让源 V 在反向构造中可跨过每个小扩张继续延拓，并且能在
$\operatorname{Ext}^1(V,V)\otimes I$
的任意方向调整这次提升。此处 I 是小扩张的核。$H^1(\mathcal O_X)=0$ 已由该篇处理。余下按 Albanese 像的维数分两种情形。

## 一　像维数至少二

由 Green–Lazarsfeld 的一般消失定理，若 $b<\dim\operatorname{alb}(X)$，则一般 $P\in\operatorname{Pic}^0(X)$ 满足 $H^b(X,P)=0$。参见[Esnault–Viehweg，第 13 节](https://page.mi.fu-berlin.de/esnault/books/esvibuch.pdf#page=141)。在这里仅需 $b=1$。

取 M 份极接近平凡、总乘积平凡的有限阶零次线 $P_i$，要求所有 $i\ne j$ 有 $H^1(P_i^\vee P_j)=0$。这可以同时做到。M 至少二时，在总乘积平凡的阿贝尔簇上，任意一项差映射均满，M 为二时用二倍映射满。故要避开的只是有限个真闭子集。有限阶点在复拓扑稠密，可选在任意小开部内。M 为一时无交叉条件。现在取
$$
                      V=L^{-n}\otimes\bigoplus_i P_i .
$$
[138 第二节](../SpinCycle/138-lifting.md)已证明这些条件足够做全阶提升，且 $\sum_i[P_i]=M$ 在整 K 群中成立。

## 二　像维数一

取 Albanese 映射的 Stein 分解 $p:X\to D$，D 是光滑连通射影曲线。由 $p_*\mathcal O_X=\mathcal O_D$ 有 $H^1(\mathcal O_D)\hookrightarrow H^1(\mathcal O_X)$。另一方面 X 的所有全纯一形式均由 Albanese 环面拉回，因而都来自 D。故该单射是同构，D 的属记为 g。这里**不要求 p 在给定变形上继续存在**。

取 D 的基本群标准发生元 $a_j,b_j$，将全部 $b_j$ 杀掉得自由群 $F_g$。复合
$$
                \pi_1(X)\longrightarrow\pi_1(D)\longrightarrow F_g
$$
诱导同构
$$
                H^1(F_g,\mathbb C)\ \longrightarrow\
                         H^1(X,\mathcal O_X).                      \tag{1}
$$
事实上其在 $H^1(D,\mathbb C)$ 的像是实 Lagrange 子空间的复化。若该像中一枚类是 $(1,0)$ 型，则它与其共轭的交配为零，正定性迫该类为零。维数同为 g，故到 $(0,1)$ 的投影是同构。

在此情形直接保留原源 $V=(L^{-n})^{\oplus M}$。反推时始终让它的变形是 $L_R^{-n}$ 张上一份从自由群表示
$$
                         \rho:F_g\to GL_M(R)
$$
得到的向量丛，表示在剩余域上平凡。具体地，所有 Artin 加厚具有同一个底拓扑空间。用上述群态射构造 R 模局部系统，再与解析结构层张量，就得到局部自由层。射影 GAGA 使它成为代数层。由自由性，在任何小扩张上都可任意提升 g 个可逆矩阵而得到下一层表示。

改变这次提升，差由 g 个 $\operatorname{Mat}_M(I)$ 中的矩阵给出。因表示在剩余域上平凡，I 又被极大理想消去，两份提升之比只用加法，给自由群上一份取值于 $\operatorname{Mat}_M(I)$ 的同态。把它按局部常值转移矩阵写出，得到的层变形差正是 (1) 张 $\operatorname{Mat}_M(I)$ 下的像。因此可实现整个 $H^1(\mathcal O_X)\otimes\operatorname{Mat}_M(I)$。这已经足够[138](../SpinCycle/138-lifting.md)中每次的箭头调整。

综上，给定 X 上的高负扭取核在适当选择源后，适用于所有 Artin 极化变形。下一份把这一步和[145](./145-exact.md)的除子修正放到同一条构造中。
