# 任意代数对应保持跨全部驻定阶的有界性

沿 [185](./185-uniform-sources.md)。$X,Y$ 光滑连通复射影，维数 $n,m\ge2$，$1\le p\le n,\ 1\le a\le m$。

**工作定理。** 对任意 $\Gamma\in CH^{m+p-a}(Y\times X)_{\mathbb Q}$，
$$
                       \Gamma_*U_Y^a\subseteq U_X^p .                 \tag{1}
$$
这不限制原表示的所有参数空间为光滑，不需要给定极化之间的相容关系。

## 一　只对光滑因子作普通陈特征的积分

先核对奇异参数上的比较。$T$ 取任意复射影概形，$\pi:Y\times T\to T$。对完美整类 $z$，其导出推前仍完美。可以局部在 $T$ 上用凝聚性和有限 Tor 振幅验证，后者由投影公式及 $Y$ 的有限上同调维数得到。任意换底的导出比较可用固定 $Y$ 的有限仿射覆盖计算，丛的 Čech 项对底平坦。

在 $T$ 的普通微分上成立
$$
                 \operatorname{ch}(\pi_!z)
                       =\int_Y \operatorname{td}(Y)
                                        \cdot\operatorname{ch}(z).    \tag{2}
$$
右边以 Künneth 分量理解。为避免对奇异 $T$ 误用光滑簇 Riemann–Roch，给出这一特定投影的验证。

在 $\mathbb C$ 上取 Hochschild 同调。用 [Keller 定理 5.2](https://arxiv.org/pdf/math/9802007#page=13) 对比完美复形范畴与从层得到的混合复形。外积给
$$
                HH(Y)\otimes HH(T)\simeq HH(Y\times T).
$$
这正是 [136](./136-orbit-vanishing.md) 使用的外积，逐因子取有限仿射覆盖后化为代数上的洗牌及有限下降。具体在范畴模型中，外积的比较可在这些仿射片的相容图上核对。对代数以自由秩一模测试 Morita 识别，外张量送两份自由秩一模到张量代数的自由秩一模，两边给同一洗牌。限制与外积作为函子相容，故该仿射比较可作同伦总化。

由 $R\pi_*(P\boxtimes Q)\simeq R\Gamma(Y,P)\otimes_{\mathbb C}Q$ 的函子同构，Hochschild 推前在该分解中正是第一因子的 $R\Gamma$ 诱导的泛函 $\tau_Y$ 张量第二因子恒等。这里只需在外积函子上比较，因为上述箭头已是等价，没有声称所有 $K_0$ 类都是外积。陈特征忘到 Hochschild 后对这个完美复形函子自然。也可对照 [Ramadoss 的积分变换比较](https://arxiv.org/pdf/0805.1760) 中的光滑源靶部分。

为标定 $\tau_Y$，注意其靶只在第零次。对光滑 $Y$，按 $1/j!$ 的 HKR 识别 $HH_0(Y)=\bigoplus_j H^j(Y,\Omega^j_Y)$。在 $Y\times Y$ 取对角结构层，沿第一因子推下得 $\mathcal O_Y$。光滑情形的普通 Riemann–Roch 给其陈特征为 $\Delta_*(\operatorname{td}(Y)^{-1})$，故
$$
          (\tau_Y\otimes1)\Delta_*(\operatorname{td}(Y)^{-1})=1 .
$$
此式唯一确定 $\tau_Y$。确实在第二因子乘任意 $u\in HH_0(Y)$ 再积分，得到
$\tau_Y(\operatorname{td}(Y)^{-1}u)=\int_Yu$，即 $\tau_Y(v)=\int_Y\operatorname{td}(Y)v$。这里没有以代数类的张成覆盖 $HH_0(Y)$。取一般 $T$，外积投到普通微分仍为外积，推前在 $T$ 上是恒等，不会把 $T$ 上被普通形式投影杀掉的量再变为普通形式项。由此得到 (2)。所需的普通陈特征比较同 1370，只在奇异因子上作投影，不假设普通形式计算其全部 Hochschild 同调。

## 二　算子与曲线拉回可交换

给定 $Y$ 上的一对 $(R,W)$。取实际整虚类 $F\in K_0(Y\times X)$ 和正整数 $d$，使
$$
                  \operatorname{ch}(F)=d\cdot
                       \Gamma\cdot\operatorname{pr}_Y^*
                                   \operatorname{td}(Y)^{-1}
$$
在有理 Chow 群中成立。存在性在光滑积上由有理陈特征满射即得。也可依余维递增，取每个循环分量的解消结构层推前，以光滑 Riemann–Roch 得首项恰为该分量，再消去其余的高次项，最后统一清分母。

在 $Y\times X\times R$ 上省略拉回记号，置 $W'=(\pi_{XR})_!(F\otimes W)$。这是固定完美整类。对每份 $g:C_l\to R$，先拉到 $C_2$ 再用 (2)。由 $F$ 的选取，积分中的 Todd 因子已准确抵消，$\Gamma$ 的总双次恰为 $(m+p-a,m+p-a)$。只看 $X$ 上的 $(p,p)$ 与参数上的 $(1,1)$，恰由 $Y$ 上的 $(a,a)$ 及同一参数项产生，因而有
$$
                \mathcal T_p(g,W')=d\cdot\Gamma_* \mathcal T_a(g,W).
$$
这里普通微分在积上按两个因子的次数直和分解。推前不改参数的微分次数与层上同调次数。公式对每个 $l$ 同时成立，无需沿 $l$ 更换 $W'$。又 $\Gamma_*A^a_{\mathbb C}(Y)\subseteq A^p_{\mathbb C}(X)$。于是
$$
                     \Gamma_*D_l(R,W)\subseteq D_l(R,W')
$$
对所有 $l$ 成立。由 185 得 (1)。同样原因使任意有限份这样的对应所生成的代数在各自次数上保持有界空间。这一传递针对真实对应，未假定 Hodge 同态均为代数。
