# 固定约化丛后哪些缺额真的可以实现

设 $a\ge1$，$A_a=\mathbb C[z]/z^a$，$B_2=\mathbb C[t]/t^2$，$X$ 为光滑连通复射影簇。固定 $X_{A_a}$ 上一份秩 $d$ 的实际丛 $P$，将其忘到 $X$ 上，得 $(R_0,J)$，其中 $J$ 为乘 $z$，每点全部为长度 $a$ 的块。在双数层的任一对 $(R,U)$ 上指定约化同构 $(R/tR,U\bmod t)\simeq(R_0,J)$。由 [III](./twisted-III.zh.md) 有一份全局自同态
$$
                    V=(U^a/t)\bmod t\in H^0(X_{A_a},\operatorname{End}P).
$$

记 $\mathrm{ob}(P)\in H^2(X_{A_a},\operatorname{End}P)$ 为从 $z^a=0$ 到 $z^{2a}=0$ 的一次提升障碍。这里 $z^a/(z^{2a})$ 通过乘 $z^a$ 与 $A_a$ 认同。则

$$
       \boxed{\quad V\text{ 为一份实际缺额}
                         \quad\Longleftrightarrow\quad
                                      V\,\mathrm{ob}(P)=0.\quad}       \tag{1}
$$

同一份 $P$ 上，允许的全部一阶读数恰是有限维线性映射的像
$$
  \boxed{
       \left\{[z^{a-1}]C_p(P,V):
             V\in\ker\!\left(H^0(\operatorname{End}P)
                 \xrightarrow{\ V\mapsto V\mathrm{ob}(P)\ }
                                H^2(\operatorname{End}P)\right)\right\}.
       }                                                             \tag{2}
$$
无需预先假定 $V$ 连同 $P$ 可延到某一更高层。

## 一　闭层障碍

取 $X$ 上仿射覆盖，每片上把 $P$ 写成 $A_a$ 上的自由模。过渡矩阵把第 $j$ 片的列送至第 $i$ 片，记为 $g_{ij}$。随意提升到 $A_{2a}$，记为 $\tilde g_{ij}$，可使逆向矩阵互逆。定义
$$
           \tilde g_{ij}\tilde g_{jk}\tilde g_{ik}^{-1}
                      =1+z^a c_{ijk}.
$$
$c_{ijk}$ 在第 $i$ 片标架中取值于 $\operatorname{End}P$。四重交上的结合律给出 Čech 二余圈条件。改变提升增加一份余边界，故其类为所述 $\mathrm{ob}(P)$。反之若此类零，正可逐片修正到 $A_{2a}$ 上一份真正丛。

## 二　同一个余圈的乘法恰好是新问题的障碍

设第 $i$ 片上 $V$ 的矩阵为 $V_i(z)$，选次数小于 $a$ 的代表。在该片取如下 $B_2[z]$ 模，系数包含该片的函数环，以列向量约定
$$
              \mathcal R_i=\operatorname{coker}
                    \left(z^a I-tV_i(z): B_2[z]^d\to B_2[z]^d\right).
$$
这是首一矩阵，余类有唯一的次数小于 $a$ 的代表。故沿 $B_2$ 方向为秩 $ad$ 的丛。乘 $z$ 给出 $U$，$U^{2a}=0$，且 $U^a/t=V_i$ 于约化层。反过来，任意给定的 $(R,U)$ 及约化同构，在每片选链首提升，以 $1,U,\ldots,U^{a-1}$ 作用即得局部基。$U^a=tV_i(U)$ 正是缺额定义，故局部呈示必如上。

过渡矩阵 $\tilde g_{ij}$ 可以直接作用于这些余核，因为
$$
               V_i\tilde g_{ij}-\tilde g_{ij}V_j=0\bmod z^a,
                       \qquad t z^a=0\text{ 于 }\mathcal R_i .
$$
它在约化层为同构，故在厚层亦为同构。每次可更改的全体过渡同构恰为左乘 $1+t b_{ij}$，其中 $b_{ij}$ 取值于 $\operatorname{End}P$。理由是两份同构之商与乘 $z$ 交换且约化恒等。现在三重交偏差成为
$$
                         1+z^a c_{ijk}=1+tV_i c_{ijk}.
$$
故消除它只须且必须解 $\delta b=-V c$。这就证明了 (1)，可行时保留约化同构的解类构成 $H^1(\operatorname{End}P)$ 的主齐性空间。取 III 的公式立得 (2)，全部这些额外选择给出的读数相同。

## 三　直接放在椭圆曲线上

依 [IV](./twisted-IV.zh.md)，任取 $X\times E$ 上每根椭圆纤维为 $F_a^{\oplus d}$ 的丛 $G_0$。椭圆 Fourier–Mukai 逆变换给一份 $P$，$z$ 取 Poincaré 的加法坐标。$\mathrm{ob}(P)$ 是这个 $P$ 自身的障碍。固定闭层 $G_0$ 后，它在所有双数变形上的 $D$ 像恰等于 (2)。事实上每份变形都对应上面的局部模型，反向把黏合的 $\mathcal R$ 正变换即可。式 (1) 刚好给出最初的限制，式 (2) 再给出读数，二者不能只看其中之一。

* 若 $V$ 可逆，则 (1) 恰要求 $P$ 能延到 $A_{2a}$。可逆只需模 $z$ 处检查。
* 若 $\mathrm{ob}(P)=0$，全部 $V$ 都已可行，哪怕 $V$ 本身尚未给出提升。特别可以先给出 $P$ 在 $A_{2a}$ 上的提升，再在 $P$ 上任选一个 $V$，不要求两者是同一方案同时给出的延拓。
* 若 $V$ 按其广义特征值分解，则 $\mathrm{ob}(P)$ 按相同直和分块。每个非零特征值块的丛必须独立延到 $A_{2a}$。零特征值块则仍只用 (1)。
* $a=2$ 时记 $\zeta\in\operatorname{Ext}^1_X(P/zP,P/zP)$ 为 $P$ 的一次变形类。原丛自同态 $V_0$ 抬到 $P$ 上当且仅当与 $\zeta$ 交换，见 normal/general 第 135 份的短正合列判据。模 $z$ 的 $\mathrm{ob}(P)$ 是通常第二阶障碍 $\zeta^2$，直接把变形过渡函数乘到 $z^2$ 项即可。因此必须再有 $V_0\zeta^2=0$。本句只为必要条件，不能用它替代完整的 (1)。

这里所给出的是固定结构上的充分性构造，不是从贝蒂有理性推出所需核中必有非零读数。特别，W1332 使每根纤维的块型均一致，却没有固定本页的 $P$。
