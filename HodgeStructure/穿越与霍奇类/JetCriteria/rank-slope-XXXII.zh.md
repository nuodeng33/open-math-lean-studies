# 驻定曲线的极点层与原始的两段有限喷射，具有相同局部奇异性

本页接 normal/general 的 [157](../PeriodTest/157-generic-all-next.md)、[172](../PeriodTest/172-stationary-reader.md)、[173](../PeriodTest/173-stable-poles.md)。工作手证，范围为任意光滑连通复射影 $X$，$n=\dim X\ge3$，包括 $H^1(\mathcal O_X)\ne0$ 的情形。

记 $P$ 为 157 中原先十四层的输入丛，参数 $w$，$P_i=P/w^iP$ 在下文忘掉 $w$ 作用，视为 $X$ 上实际丛。令
$$
                           \mathcal H=P_2\oplus P_5 .
$$
若输入给普通读数 $e$，则有下列结论。

* 173 中可让 $W$ 为两两相异的充分高次线丛的和，保留其全部结论。实际支撑层 $Q$ 为一张整正规丰沛除子上的稳定秩一极大 Cohen–Macaulay 层。
* 此时 $Q$ 与 $\mathcal H$ 的充分高扭生成框架，在各自的普通 Quot 概形上有同一个光滑局部奇异性类型，即有一张带点概形向两边都是光滑。特别在一点处半正规当且仅当在另一点处半正规。
* 所以只须原簇上这一对固定的两层和五层底丛的**直和**在框架处半正规，$e$ 若贝蒂有理就为有理代数。反之，若 $e$ 贝蒂有理却不代数，则每一份实现此读数的十四层输入均迫使这对底丛的直和在框架处非半正规。这里用普通参数概形，不要求选取 GIT 粗模空间。

## 一　先识别 $\mathcal H$

取 157 的 $k=2$。在补长前的约化上，按主册 W1344 第一节，有
$$
  R_0=(K_0\oplus K_1\oplus G)\otimes_{\mathbb C[w]/w^{14}}P,
   \qquad w=W_0,
$$
其中 $W_0$ 是 157 的七阶表组装出的数值矩阵，沿各槽为 $A$，另有 $K_0\to G$。约化算子 $n_0$ 把 $K_0$ 送往 $K_1$，杀掉其余两槽。因 $P$ 在十四层上局部自由，先算 $\ker n_0/\operatorname{im}n_0$ 再张 $P$ 与先张后算相同。其上仅剩 $G$，$w$ 按 $A$ 作用，链长二及五，故结果就是本页的 $\mathcal H$。它不依赖于 $P$ 的箭头 $M$ 及第六层以后的提升数据。

## 二　改用间隔充分大的正扭

设 $q=\operatorname{rk}\mathcal H$，固定很丰沛线丛 $H$。取
$$
   W=\bigoplus_{\ell=1}^q H^{N_\ell},\qquad
   N_1\gg0,\qquad N_{\ell+1}-N_\ell\gg0 .
$$
则
$$
 \begin{split}
  \operatorname{Ext}^1(\mathcal H,W)&=0,\qquad
        \operatorname{Ext}^i(W,\mathcal H)=0\quad(i=0,1,2),\\
  \operatorname{Ext}^1(W,W)&=\bigoplus_{\ell=1}^q H^1(X,\mathcal O_X).
 \end{split}                                                       \tag{1}
$$

正扭用 Serre 消失，负扭经 Serre 对偶后用同一定理，第二个消失要求 $n\ge3$。157 末节的 $S$ 逐个目标坐标可独立选，且 173 第一节的截面满射也逐坐标成立。故可取一般
$$
      0\longrightarrow\mathcal H\xrightarrow{\sigma}W
                         \xrightarrow{u}Q\longrightarrow0.          \tag{2}
$$
约化层核仍是 $B\oplus W$，其中 $B=\operatorname{im}n_0$，同一份 $Q$ 正是 172 所用的扭层。173 的一阶射流和行列式证明只需每行独立的一阶射流，故原样有效。

## 三　在 Quot 开图上直接作两次光滑映射

在 $\mathcal H,Q$ 的高扭生成框架的 Quot 开图中，各自要求用所选的基给出零次截面的同构，正次上同调消失。对 $\mathcal H$ 还要求是丛。在足够小的开部取如下带框架参数。

1. 一份变动的 $\mathcal H'$ 及前述框架；
2. 每条 $H^{N_\ell}$ 在 $\operatorname{Pic}^0(X)$ 内各自独立的平移，取 Poincaré 丛得到直和 $W'$；
3. 一枚态射 $\mathcal H'\to W'$，在每根纤维上为层单射；
4. 为相应余核选一组高扭后的生成基。

第三项只需在给定点邻域考察，纤维层单射等同于行列式不恒零，余核遂对底平坦。由 (1) 第一项与上同调换底，这张参数图在 (2) 附近向 $\mathcal H$ 的框架图光滑。具体第三项为向量丛开集，第四项为标架丛。

再看向 $Q$ 框架图的投影。取局部 Artin 底的一次小扩张，核 $J$ 被极大理想杀掉，给定下层全部数据及已提起的高层余核和其框架。先任意提起线丛表，这是 Picard 簇光滑性。提起满射 $u$ 的障碍落在 $\operatorname{Ext}^1(W,Q)\otimes J$。改动线丛表的提升时，障碍的改变量正是
$$
     \left(\bigoplus_{\ell=1}^q H^1(\mathcal O_X)\right)\otimes J
     =\operatorname{Ext}^1(W,W)\otimes J
       \xrightarrow{\ \pm u_*\ }\operatorname{Ext}^1(W,Q)\otimes J .
$$
确实在仿射开覆盖上逐片提起 $u$，重叠差是 $W^\vee\otimes Q\otimes J$ 的一次余圈，修改 $W$ 的过渡函数便添其与 $u$ 的复合。由 (2) 和 (1) 的 $\operatorname{Ext}^2(W,\mathcal H)=0$，该改变量满射。故可实现提起，满射性由 Nakayama 保留。核对底平坦、约化为丛，故仍为丛。最后高扭生成基自由提起，完成小扩张检验。这证明第二张投影也光滑。

半正规性随光滑基变换保持，且沿光滑覆盖下降，也可在带点的局部环由忠实平坦下降平方立方判据。故两边的半正规性同时成立或同时失败。需要强调这是**某一点**的性质，不能由框架图在一般位置半正规替代。
