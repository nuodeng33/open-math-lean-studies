# 截面可有任意奇异和重数时，二阶线丛仍可回到光滑原簇

令 $Y$ 为光滑连通复射影簇，$\dim Y=h\ge3$。令 $D$ 为任一非零丰沛有效 Cartier 除子，可奇异、可约或非约化。对 $h=3$，另设
$$
 H^2(Y,\Omega_Y^1(-D))=0 .
 \tag{1}
$$
[第 39 份](./39-moving-divisors.zh.md)给出一条可允许 $Y$ 移动的统一条件。对 $h\ge4$ 不要求 (1)。

**手证。** 对 $m\ge2$，有整群同构
$$
             \operatorname{Pic}(Y)\ \xrightarrow{\sim}\ \operatorname{Pic}(mD).
$$
若 $h\ge4$，也允许 $m=1$。这使第 39 份中光滑 $Y$ 的结论无需再假设 $D$ 光滑。

## 1　拓扑和解析比较

在指数列中把 $\mathbb Z$ 的嵌入规范化为 $2\pi i\,\mathbb Z$。$U=Y\setminus D$ 光滑仿射，具有实维至多 $h$ 的 CW 模型，故
$$
     H^i(Y,D;\mathbb Z)=H_{2h-i}(U,\mathbb Z)
$$
对 $i<h$ 为零，对 $i=h$ 为自由群。特别 $H^1$ 整群同构，$H^2$ 单射且余核无挠，$h\ge4$ 时也是同构。

另一方面 Serre 对偶和 Kodaira 消失给 $H^i(Y,\mathcal O_Y(-mD))=0$ 对 $i<h$ 成立。故 $H^1(\mathcal O)$ 同构，$H^2(\mathcal O)$ 单射。解析指数列对非约化空间也正合，局部单位的幂零部分有有限对数。由射影 GAGA 和指数列图追踪，只要给定线丛 $M_m$ 的整拓扑第一类来自 $Y$，则 $M_m$ 唯一来自 $Y$。这也已经处理 $h\ge4$。

## 2　光滑解消和低权

设 $h=3$。令 $V=D_{\rm red}$，取每个分量的光滑射影解消之不交并 $\widetilde V\to V$。$M_m$ 在 $2D$ 上限制的过渡函数，经 $d\log$ 再沿 $D$ 取系数，给
$$
 \xi\in H^1(D,\Omega_Y^1|_D)
$$
因为 $\Omega^1_{2D}|_D=\Omega_Y^1|_D$。由 (1) 选一份 $\eta\in H^1(Y,\Omega_Y^1)$ 提升它。依微分第一类与拓扑第一类的常数约定同时归一后，$\eta$ 在 $\widetilde V$ 的限制正是 $c_1(M_m|_{\widetilde V})$。直接把过渡函数拉到各光滑分量可见。这一步只在光滑簇上比较 Dolbeault 与奇异上同调。

在 $H^2(V,\mathbb C)$ 考虑 $\beta=c_1(M_m)-\eta|_V$。由 Deligne 的纯权商性质，$\beta$ 落在 $W_1$，因为到 $\widetilde V$ 的拉回为零。可参看 [Deligne，Théorie de Hodge III，命题 8.2.5](https://www.numdam.org/item/PMIHES_1974__44__5_0/) 及[对适当满射的表述](https://www.dpmms.cam.ac.uk/~ds2016/g1maps_vz.pdf#page=8)。

两项均在 $F^1\cap\overline{F^1}$ 中。$\eta$ 的情形由函子性得到，$M_m|_V$ 的情形可将线丛写成两份很丰沛线丛之差，从射影空间拉回。于是 $\beta=0$，因为权至多一的混合霍奇结构在该交集中为零，逐个纯权商即可检验。这里不需要预先知道 $\eta$ 有理。

故 $c_1(M_m)$ 落在 $H^2(Y,\mathbb C)$ 的像中。由第 1 节整余核无挠，整类也来自 $H^2(Y,\mathbb Z)$，从而得到线丛同构。结论只用到一次加厚，所需额外假设仅是一条针对 $Y$ 的消失。
