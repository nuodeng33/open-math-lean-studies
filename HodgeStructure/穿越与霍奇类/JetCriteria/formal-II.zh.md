# 一阶读数的有理部分　单条椭圆曲线已经适用于任意复射影簇

沿用 [I](./formal-I.zh.md) 的手证。设 $X$ 光滑连通复射影，$\dim X=b$，$p\ge1$，取**任意**光滑连通复射影曲线 $C$ 和 $A=\mathbb C[[t]]$。记
$$
 H=\operatorname{Hdg}^p(X)_{\mathbb Q}
                  \subset H^{2p}(X,\mathbb Q(p)),\qquad
 A^p=\operatorname{span}_{\mathbb Q}\{[Z]:\operatorname{codim} Z=p\}.
$$
以下统一用代数陈特征的比较归一化。固定一份有理 Hodge 投影 $P_H$ 到 $H$，存在性由极化。未假设 $P_H$ 为代数对应。对 $X\times C$ 取第 I 稿 $J_1$ 的第 $p+1$ 项，再保留
$$
             H^p(X,\Omega_X^p)\otimes H^1(C,\mathcal O_C)
                              \otimes A\,dt
$$
这一 Künneth 片，记为 $D_C$。这比指定整份 $J_1$ 的所有其它分量为零更宽。

**结论。**
$$
  \boxed{
 (P_H\otimes1)\,D_C K_0((X\times C)_A)
      =(A^p\otimes_\mathbb Q\mathbb C)\otimes H^1(C,\mathcal O_C)
                                      \otimes A\,dt .}                \tag{1}
$$
右边事实上由实际秩 $2(b+1)$、约化整类为秩的丛实现，且可让另一切 Künneth 片为零。投影仅用于陈述任意输入的上界。

## 一　投影可以在两条曲线上完成

按 I 的切曲线论证，对任意系数只需处理
$$
                  \Gamma\in\mathrm{CH}^{p+1}(X\times T\times C)_\mathbb Q,
$$
$T$ 为光滑射影曲线。设 $\gamma$ 是它在
$H^{2p}(X)\otimes H^1(T)\otimes H^1(C)$ 中的分量。作投影后，由有理霍奇性，
$$
     (P_H\otimes1)\gamma\in H\otimes D,\qquad
     D=\operatorname{Hdg}^1(T\times C)_\mathbb Q
                            \cap (H^1(T)\otimes H^1(C))(1).
$$
曲线乘积上的交型在 $D$ 上非退化。该片与两份坐标极化正交，在 $(1,1)$ 实型上用 Hodge 指数定理即可。选 $D$ 中一对交型对偶的有理基。由 Lefschetz $(1,1)$ 定理，每一份对偶基都有实际有理除子 $L_i$ 表示。于是 $(P_H\otimes1)\gamma$ 的每枚 $H$ 系数都是
$$
           P_H\,\operatorname{pr}_{X,*}([\Gamma]\cdot\operatorname{pr}_{TC}^*[L_i])
           =\operatorname{cl}\!\left(
                 \operatorname{pr}_{X,*}(\Gamma\cdot\operatorname{pr}_{TC}^*L_i)\right).
$$
右侧为真正的有理循环。这个等式只用 $P_H$ 在有理霍奇子空间上恒等。尤其不论取哪一份极化分裂，结论都成立。于是 $(P_H\otimes1)\gamma$ 在 $A^p\otimes D$ 内，对 $H^{1,0}(T)\otimes H^{0,1}(C)$ 的取值亦然。这证明了式 (1) 的包含。

## 二　指定全部系数的实现

对给定循环 $Z\in\mathrm{CH}^p(X)_\mathbb Q$，取 $T=C$，$\Gamma=Z\boxtimes \Delta_C$ 即有
$$
       \operatorname{cl}(Z)\otimes H^{0,1}(C)
                          \ \subseteq\ L^{p,p+1}(X\times C).
$$
因而由 I 的正向构造得到完整等式与秩界。还有一份更直接的构造。先把各有理循环清分母，取整虚类 $Z_i'$ 使 $\mathrm{ch}_q(Z_i')=0$ 对 $q<p$、$\mathrm{ch}_p(Z_i')$ 为给定的非零整数倍。用 $\operatorname{Pic}^0(C)$ 的形式对数取 Poincaré 线丛沿任意给定形式弧的拉回 $\mathcal P_i$。对应不变微分的拉回可以任意指定，因为特征零下任意一元形式幂级数可逐项积分，且
$$
          T_0\operatorname{Pic}^0(C)=H^1(C,\mathcal O_C).
$$
于是 $\sum Z_i'\boxtimes(\mathcal P_i-\mathcal O)$ 给全部所需系数。有限个整数倍率用弧参数吸收。取正扭降秩时全部低于 $p+1$ 的普通陈特征仍为零。

## 三　原猜想在一阶处的精确量词

固定一张椭圆曲线 $E$ 及 $0\ne u\in H^1(E,\mathcal O_E)$。对任意 $e\in H$，等价成立

* $e$ 有有理代数代表。
* 在 $X\times E\times\operatorname{Spec}\mathbb C[[t]]$ 上存在一份秩 $2(b+1)$、闭纤维整类为秩的实际丛，$D_E$ 的恒定项为 $e\otimes u\,dt$。
* 允许任意秩或整虚类，在任意预定阶 $j\ge0$，只要 $D_E$ 的 $t^jdt$ 系数在该一维 $E$ 因子上读作 $e$，不必指定其它分量。

任一这样的投影系数已经等于自己的 $P_H$ 投影。由 (1) 它在复化代数向量空间中，因贝蒂有理而可直接解有理线性方程。正向甚至可以同时指定全部系数。第一阶只涉及双数环 $\mathbb C[t]/t^2$ 上的限制，然而声明中要求的是有一份在整个 $\mathbb C[[t]]$ 上的丛，不是双数环上任意选到一份丛。各有限阶有相容整类本身还不够。

如目标空间是任一可由代数对应投影得到的纯 $(p,p)$ 有理子空间 $W$，可把 (1) 中投影进一步接到 $W$。此时整个该投影的像就是 $W\cap A^p$ 的复化张量上面两项。因为这份另加的投影本身是代数的，不会将代数类送出该空间。特别当 $W$ 为一条线时，**任意阶出现一次非零系数即可取回循环**，无需指定具体归一化。下一稿将此判据落实到双平面二十一次积的全部有限阶。

作为比较，Bloch–Esnault–Kerz 研究 [特征零下的变形、问题 1.5 和附录 B](https://content.algebraicgeometry.nl/2014-3/2014-3-015.pdf#page=3)。本节的直接几何来源是固定簇上由曲线给出的代数对应，判定的是普通一阶或指定高阶的一个分量。没有从一般变形问题中推断所有形式 $K_0$ 类都能代数化，也没有将该文的问题 1.5 当成可用的定理。
