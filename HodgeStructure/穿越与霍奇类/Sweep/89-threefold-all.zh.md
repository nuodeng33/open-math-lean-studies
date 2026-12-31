# 三维高次超曲面因子的整坐标及多份独立输入

用[第 85 份](./85-hypersurface-grid.zh.md)和[第 88 份](./88-slant-integral.zh.md)。设 $Y\subset\mathbb P^4$ 为相对任意固定光滑复射影 $X$ 的很一般充分高次 $d$ 超曲面。记 $H^4(Y,\mathbb Z)=\mathbb Z\eta$，$\int_Yh\eta=1$，$\beta=b_3(Y)$。

## 1　只有一个坐标还需区分格

在 $X\times Y$ 的余维 $p$ 代数循环类中，$H^3(Y)$ 方向均为零，$1,h,[\mathrm{pt}]$ 三个方向分别恰好给 $\mathcal A^{p}(X),\mathcal A^{p-1}(X),\mathcal A^{p-3}(X)$。这些方向均可独立取值。记 $\eta$ 坐标的实际像为 $K$，则
$$
      d\mathcal A^{p-2}(X)\ \subseteq\ K\
        \subseteq\ \mathcal A^{p-2}(X)
                \cap \bigl(d H^{2p-4}(X,\mathbb Z)
                                  +H^{2p-4}(X,\mathbb Z)_{\rm tors}\bigr).
                                                                    \tag{1}
$$
两侧在 $H^{2p-4}(X,\mathbb Z)$ 无挠且 $\mathcal A^{p-2}(X)$ 饱和时相等。若相应的所有整霍奇类已代数，饱和性自动成立。

例如当 $X$ 全部整霍奇猜想成立且所有偶次群无挠，记 $a_j=\operatorname{rank}\mathcal A^j(X)$，则有
$$
             \mathcal Z^p(X\times Y)\simeq
                    (\mathbb Z/d)^{a_{p-2}}
                      \oplus H^{2p-3}(X,\mathbb Z)_{\rm tors}^{\oplus\beta}.
                                                                    \tag{2}
$$
第一项来自自由格中代数周期的整倍数，第二项来自整上同调本身的挠元素。此公式特别适用于任意 K3 曲面作为固定的 $X$，不要求其 Picard 秩为一或对称群一般。

## 2　若干份互素次数可完全相乘

取 $s$ 张三维超曲面 $Y_i\subset\mathbb P^4$，次数 $d_i$ 都充分大，标记在各完整线性系的乘积中很一般。Nori 所需下限只以单个射影四维原簇为输入。先取 $X$ 为点，记 $U=\prod_i Y_i$。

所有有理霍奇类及整霍奇类都只在各因子偶次项的张量上。逐份取第 85 份的有理交叉结论即可，因为各因子的整上同调无挠。对混合参数的一般性可以这样核查。若有非零交叉霍奇坐标，在整个参数积的很一般点，霍奇轨迹给有限单值轨道；再只移动一份出现 $H^3$ 的参数，得同一矛盾。代数循环的整读数按各因子也可同时检验。对任一支配完整参数积的相对 Hilbert 光滑层，固定其余一般参数，限制到该因子的完整系的开部，仍有支配片。沿连通层搬移类，低偶次、点和 $\eta_i$ 均为单值固定类。可先在每份支配层上逐因子取适合的一点计算，再搬回。这样不要求可数个坏集在参数积中的任意指定纤维上都仍然为真子集。

用 $a_i\in\{0,1,2,3\}$ 表示第 $i$ 个坐标的余维，对应 $1,h_i,\eta_i,[\mathrm{pt}]$。记
$$
           D_{\mathbf a}=\prod_{a_i=2} d_i,\qquad
           L_{\mathbf a}=\operatorname{lcm}_{a_i=2}(d_i)
$$
两者空集均取一。对每个 $\sum_i a_i=p$ 的坐标，任意整代数循环的系数都被 $L_{\mathbf a}$ 整除。这由第 88 份对每个 $i$ 取全部其余因子的积作固定 $X$ 得到。反向外积 $h_i^2=d_i\eta_i$ 等实际循环可在各坐标独立达到 $D_{\mathbf a}$ 倍。故次数两两互素时，
$$
                    \mathcal Z^p(U)\simeq
                \bigoplus_{\sum a_i=p}\mathbb Z/D_{\mathbf a}.       \tag{3}
$$
若有相同素因子，本页只证夹在这两个显式矩形子格之间的结论。不能单凭多次独立整除把最小公倍数改成乘积。

## 3　还可保留一个自由固定原簇

若 $X$ 的全部整上同调无挠，且所有整霍奇类已代数，$X\times U$ 的对应式为
$$
          \mathcal Z^p(X\times U)\simeq
           \bigoplus_{\mathbf a}
                       (\mathbb Z/D_{\mathbf a})^{a_{p-\sum a_i}},
$$
其中指数里的 $a_j$ 指第 1 节的秩，坐标 $\mathbf a$ 仍按第 2 节。为避免混淆也可把秩写成 $\operatorname{rank}\mathcal A^{p-\sum a_i}(X)$。证明在 $X$ 的相应整霍奇子格上选基。该子格无挠且饱和，各次整数整除在这组基上逐个成立，所有外积下界都可实现。若固定原簇只知有理猜想，则整式不在本命题范围内。
