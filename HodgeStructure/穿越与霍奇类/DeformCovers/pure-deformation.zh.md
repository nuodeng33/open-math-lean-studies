# 一份有限覆盖的任意无穷小变形会把原来的向量丛带回来

独立工作稿。这里研究主稿第 1133 份那种覆盖。假如一枚中央循环在某个特殊点已经构成覆盖，是否只移动覆盖、允许忘掉原方程，就能比移动定义丛更容易？下列证明给出一个局部精确结论。它不证明一般有理霍奇猜想。

## 1 陈述

令 $X$ 光滑连通复射影，$n=\dim X\ge2$。令 $F$ 为秩 $h\ge2$ 的向量丛，$k\ge2$。设
$$
  Y=Z(s)\subset X\times\mathbb P^h,\qquad
    s\in H^0(X\times\mathbb P^h,F\boxtimes\mathcal O(k))
$$
为光滑预期维数的零集，$f:Y\to X$ 为有限平坦满射。假定
$$
 H^1(X,F)=0,\quad H^1(X,\det F^\vee)=0,\qquad
 H^0(X,\det F^\vee)=H^0(X,\Lambda^{h-1}F^\vee)=0.                   \tag{1}
$$
这里 $H^1(X,\det F^\vee)$ 的记号指 $\det(F^\vee)$。这些消失对固定 $F_0$ 的充分高扭转 $F=F_0(tL)$ 由 Serre 消失及对偶成立。第 1133 份的一枚特殊线丛也可保留，因所有扭转都趋于正无穷。

令 $A$ 为任何局部 Artin 复代数，剩余域为 $\mathbb C$，$X_A$ 为 $X$ 的光滑变形。则
$$
   \boxed{\quad f\text{ 在 }X_A\text{ 上能提升为有限平坦覆盖}
        \ \Longleftrightarrow\ F\text{ 在 }X_A\text{ 上能提升为向量丛}.\quad}      \tag{2}
$$
左端只给有限映射的提升与特殊纤维的识别。不要求它仍带射影坐标、给定线丛、预选嵌入或方程，甚至无需在 $X_A$ 上预选极化。每份这样的提升都可在某个相对射影丛中重新写成一份向量丛截面零集。此处比较存在性，不声称两个变形函子同构。

## 2 即使未指定相对超平面也可恢复

记 $V=\mathcal O_Y(1)$，$d=k^h$。在 $\operatorname{Pic}(X)$ **整系数**下有
$$
      \operatorname{Nm}_f V=(\det F)^{k^{h-1}},\qquad
      \omega_{Y/X}=f^*(\det F)\otimes V^{hk-h-1}.
$$
第一式可取一枚有理截面的除子作有限平坦范数，其除子即推前，再按 $[Y]=c_h(F\boxtimes\mathcal O(k))$ 和射影丛公式计算 $f_*c_1(V)=k^{h-1}c_1(F)$。有限平坦范数也可用行列式定义，见 [Stacks 的范数构造](https://stacks.math.columbia.edu/tag/0BCZ)。第二式是伴随。由此
$$
                  \operatorname{Nm}_f\omega_{Y/X}=(\det F)^m,\qquad
                           m=k^{h-1}(h+1)(k-1).
$$
记 $e=hk-h-1>0$，于是
$$
        V^{em}=\omega_{Y/X}^{m}\otimes
                   f^*(\operatorname{Nm}_f\omega_{Y/X})^{-1}.        \tag{3}
$$

若已给 $f_A:Y_A\to X_A$ 有限平坦提升，$Y_A$ 对 $A$ 平坦且特殊纤维光滑，故为光滑变形。式 (3) 右边自动提升到 $Y_A$，因此 $V$ 也能提升，记为 $V_A$。具体地，取各阶小扩张，线丛提升的障碍在 $H^2(Y,\mathcal O_Y)$ 乘扩张核里。取正整数幂使障碍乘该整数，故右边已提升使本身无障碍。对于提升的选择，用 $H^1(Y,\mathcal O_Y)$ 乘扩张核中能除以 $em$，可调到指定的 $em$ 次幂。也可取一组局部标架，在模零幂理想的单位群上用二项式级数取唯一的指定根。特征零在此确实有用。

## 3 恢复射影坐标所在的子丛

记 $p:X\times\mathbb P^h\to X$。有子丛及商丛
$$
         0\to T=H^0(\mathbb P^h,\mathcal O(1))\otimes\mathcal O_X
                    \longrightarrow f_*V\longrightarrow Q\to0 .
$$
对每个点，有限平坦纤维是 $h$ 个 $k$ 次式的零维完全交。因 $k\ge2$，其一次理想为零，这也可直接用下面的 Koszul 计算在该点作出。故首箭头逐点单射而商局部自由。

把 $Y$ 的 Koszul 解消扭 $\mathcal O(1)$。第 $-j$ 项为 $\Lambda^j F^\vee\boxtimes\mathcal O(1-jk)$。$j\ge1$ 时仅在竖直次数 $h$ 可能非零。总次数零只有 $(0,0)$ 和 $(-h,h)$，后者取到下一项的核，没有后续非零微分。因此有正合列
$$
    0\to Q\to\det F^\vee\otimes H^h(\mathcal O(1-hk))
         \to\Lambda^{h-1} F^\vee\otimes H^h(\mathcal O(1-(h-1)k)).
$$
末箭头只要求在中项正合。由 (1)，$H^0(Q)=H^1(Q)=0$。第二个消失用到末项没有全局截面。

现在 $f_{A*}V_A$ 为向量丛。子丛 $T$ 能逐步唯一提升到子丛 $T_A$。事实上在小扩张上局部提升被选的直和块，两个选择之差是 $\operatorname{Hom}(T,Q)$ 乘扩张核中的截面。交叠上的差构成一次上同调障碍，刚证的消失使它们能拼接，零次消失给唯一性。$T_A$ 本身未必平凡。

评价 $f_A^*T_A\to V_A$ 在特殊纤维满射，故由 Nakayama 在整个变形上满射。按商线规范得到
$$
                      Y_A\hookrightarrow P_A=\mathbb P_{X_A}(T_A).
$$
这是闭嵌入。它是有限映射，因为是有限映射经过相对分离靶的图，再接有限换底。特殊纤维上结构层映射满，故有限推前后再用 Nakayama 可知变形上的结构层映射满。

## 4 从相对 $k$ 次方程恢复 $F^\vee$

写 $\mathcal I_A$ 为 $Y_A\subset P_A$ 的理想，$p_A:P_A\to X_A$。因理想正合列中后两项均对 $A$ 平坦，$\mathcal I_A$ 也对 $A$ 平坦，且缩到任何商环均为相应闭嵌入的理想。考察
$$
                             \mathcal G_A=\mathcal I_A(k).
$$
先只在特殊纤维计算，省略下标。理想的 Koszul 解消在次数 $1-j$ 的项为
$$
            \Lambda^j F^\vee\boxtimes\mathcal O((1-j)k),
                              \quad 1\le j\le h.
$$
首项 $j=1$ 只在竖直零次出现，余项只在竖直 $h$ 次可能出现。于是
$$
       p_*\mathcal G=F^\vee,\qquad
       R^1p_*\mathcal G\ \hookrightarrow\
                \det F^\vee\otimes H^h(\mathcal O((1-h)k)).          \tag{4}
$$
右边只写**单射**。若 $h>2$，一般还要取沿上行第一微分的核，不可写成整份行列式空间。由 (1) 得
$$
        \operatorname{Hom}_X(F^\vee,R^1p_*\mathcal G)
                \subset H^0(X,F\otimes\det F^\vee)
                         \otimes H^h(\mathcal O((1-h)k))=0.
$$

这里不假设 $R^1p_{A*}\mathcal G_A$ 局部自由或与换底交换。设 $A\to A'$ 是小扩张，核 $J$ 被最大理想消去。把特殊纤维和 $A'$ 上的层按闭嵌入视为 $P_A$ 上的层。由对 $A$ 平坦，有
$$
             0\to J\otimes_\mathbb C\mathcal G\to
                 \mathcal G_A\to\mathcal G_{A'}\to0 .
$$
闭嵌入推前正合，故在 $X_A$ 上的低次正合列正是
$$
 0\to J\otimes F^\vee\to p_{A*}\mathcal G_A\to
 p_{A'*}\mathcal G_{A'}\xrightarrow{\partial}
                      J\otimes R^1p_*\mathcal G .
$$
只用**特殊纤维的** $R^1$。归纳假设 $p_{A'*}\mathcal G_{A'}$ 已是变形 $F^\vee$ 的向量丛。因右端被最大理想杀掉，$\partial$ 经过其特殊纤维 $F^\vee$ 分解，由上述 Hom 消失必为零。

为核实中间层局部自由，取 $p_{A'*}\mathcal G_{A'}$ 的局部标架，缩小底后提升各基元到 $p_{A*}\mathcal G_A$。它们定义从 $\mathcal O_{X_A}^{h}$ 到中间层的映射。按 $A'$ 约化是所选标架的同构。由 $\mathcal G_A$ 的平坦性，乘以 $J$ 后恰是这组特殊纤维基元张量 $J$，故也在左端给出同构。由两条短正合列得到中间同构，且回到 $A'$ 得原层。于是 $F_A=(p_{A*}\mathcal G_A)^\vee$ 为 $F$ 的向量丛提升。

评价 $p_A^*F_A^\vee\to\mathcal I_A(k)$ 在特殊纤维就是原方程的生成映射。Nakayama 给全局满射，故 $Y_A$ 确实仍是 $p_A^*F_A\otimes\mathcal O_{P_A}(k)$ 一枚截面的零集。

## 5 反向及适用范围

反向，若 $F_A$ 已经给出，可直接用平凡相对射影空间 $X_A\times\mathbb P^h$。因 (1) 和射影空间正次扭转的上同调，原截面在每个小扩张上的阻碍群为零，故可逐步提升。特殊纤维正则零集的方程在平坦环境提升后仍给对 $A$ 平坦的零集，可逐项用非零因子和平坦局部判据，也可用 Koszul 解消对小扩张归纳。特殊纤维有限，故提升后的射影映射仍适当拟有限，即有限。有限推前结构层对 $A$ 平坦且特殊纤维是 $X$ 上向量丛，按上一节的局部标架论证仍为向量丛，即有限平坦。式 (2) 成立。

第一阶时这说明覆盖提升的允许性与原定义丛的 Atiyah 障碍是否为零完全一致。任意有限阶时是存在性逐阶等价。若给一份相容的形式提升，前述根、子丛和方程也可按阶相容恢复。并非任取各阶互不相干的提升就已得到一个代数家庭。本结论也不把不同的中央覆盖混同。把同一霍奇类写成另一张覆盖或另一份实际丛，提升困难可能改变。

比较文献可参看 [Deopurkar–Patel 的有限覆盖与向量丛](https://ananddeopurkar.org/papers/ebundle.pdf)。标准有限覆盖构造中 Tschirnhausen 丛通常有秩 $\deg f-1$。此处取回的是给定完全交模型的秩 $h$ 方程丛，$\deg f=k^h$，还允许由 $\operatorname{Pic}^0$ 产生的相对坐标丛变动。定向检索尚未确认是否有完全相同的表述。
