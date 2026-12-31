# 用三次有限系数支撑直接实现任意有限群

这里另给[第 75 份](./75-cyclic-prescribed.zh.md)之后的独立路线，去掉八重数。任意有限群在本页均指有限阿贝尔群。使用同组加权中心和[第 63 份第 1 节](../PeriodTest/63-coniveau.zh.md)的整角环面支撑包含。**不使用** Nori 连通性、混合霍奇类铺开、全体截面循环的整霍奇提升或 AJ 全像计算。以下仍为手证。

## 1　任意四维输入的上界

令 $X$ 为光滑连通复射影四维簇，$H^3(X,\mathbb Z)=0$，$G=H^4(X,\mathbb Z)_{\rm tors}$。取任一很丰沛 $L$ 及很一般光滑 $Y\in |L^d|$，$d\ge5$。有
$$
             \operatorname{Griff}^2(Y)_{\rm tors}
                              \ \hookrightarrow\ G.                 \tag{1}
$$
这里的次数范围只使用局部退化及完整线性系中单节点可分离性。

确实，整弱 Lefschetz 与泛系数定理给 $H^3(Y,\mathbb Z)$ 无挠。又 $H^4(Y,\mathbb Z)$ 同构于 $H_2(Y,\mathbb Z)=H_2(X,\mathbb Z)$，其挠部由 $H^3(X,\mathbb Z)=0$ 排除。第 63 份在整系数上给 $H^3(Y,\mathbb Z)$ 向泛点单射。记其像为 $L_Y$，整不分歧群为 $U_Y$。对每个 $n\ge2$，由[第 73 份的 Bloch–Ogus 正合列](./73-cyclic-griffiths.zh.md)有
$$
   \operatorname{Griff}^2(Y)[n]
       \simeq (U_Y/L_Y)[n]
       \simeq \ker\!\left(H^3(Y,\mathbb Z/n)\to H^3(\mathbb C(Y),\mathbb Z/n)\right).
                                                                    \tag{2}
$$
具体将 $n\lambda\in L_Y$ 的唯一整全局代表模 $n$。反过来右端元素由整全局类提升，因为 $H^4(Y)$ 无挠。它在整泛点上的读数可被 $n$ 除尽，来自有向极限的系数长正合列。所得商唯一，因为整泛点群无挠；并且不分歧，因为每份留数群也无挠。这两个操作互逆。

按第 63 份的任意系数结论，右端是
$$
 N^1H^3(Y,\mathbb Z/n)
              \subseteq i^*H^3(X,\mathbb Z/n)
                \simeq H^3(X,\mathbb Z/n)
                \xrightarrow[\ \sim\ ]{\beta_n}G[n].
$$
第二步用有限系数弱 Lefschetz 单射，第三步用 $H^3(X,\mathbb Z)=0$。若 $n\mid m$，从 $\operatorname{Griff}^2(Y)[n]$ 到 $[m]$ 对应于系数映射 $a\bmod n\mapsto (m/n)a\bmod m$，它和上述 Bockstein 向 $G$ 的读数相容。故得 (1)。

## 2　达到上界的实际充分条件

若 $G$ 由光滑除子 $j_k:D_k\to X$ 上的整二次挠类经 Gysin 的像生成，则 (1) 是同构。取共同 $n$ 消去所选有限组除子挠输入。每个输入 $b_k\in H^2(D_k,\mathbb Z)[n]$ 是 $H^1(D_k,\mathbb Z/n)$ 中某类 $a_k$ 的 Bockstein。由 Thom 类的整定向，$\beta_n(j_{k*}a_k)=j_{k*}b_k$。这些三次有限系数向量限制到 $Y$ 后支撑在 $D_k\cap Y$ 上，确属式 (2) 右侧。故 $\operatorname{Griff}^2(Y)[n]$ 已经命中整个 $G$，结合 (1) 得证。这里不要强行让 $n$ 等于 $G$ 的指数，除子上的原像可能有更高阶。

同理，若若干光滑射影三维簇适当映到 $X$，三次有限系数 Gysin 的像仍支撑在真闭集内，以上论证同样适用。

## 3　无八重数的实现

取同组加权构造的 $n_{\rm old}=2$、$r_{\rm old}=0$，即[第 64 份](../PeriodTest/64-stack-review.zh.md)核查的五维光滑射影 $V$。任意指定 $G=\bigoplus_i\mathbb Z/m_i$，该构造给 $H^3(V,\mathbb Z)=0$，$H^4(V,\mathbb Z)_{\rm tors}=G$，各挠坐标由 $E_i H$ 给出。$H$ 在光滑除子 $E_i$ 上的限制被 $m_i$ 消去，因为 $H^{\otimes m_i}$ 在其上有无零点截面。

取 $V$ 上任一一般很丰沛光滑截面 $X^4$，与各 $E_i$ 横截。弱 Lefschetz 给单连通、$H^3(X)=0$，第四次是饱和单射，故 $G$ 仍恰为全部第四次挠群。原来的挠坐标是 $H|_{D_i}$ 在 $D_i=E_i\cap X$ 上经 Gysin 的像。因此对 $X$ 任一很丰沛极化的很一般 $d\ge5$ 次三维截面 $Y$，
$$
        \operatorname{Griff}^2(Y)_{\rm tors}\simeq G,
               \qquad \pi_1(Y)=0.
$$
这给出在较低次数范围仍有效的分类，所需的几何存在性只在初始加权模型中。由于全部三次整类向泛点单射，$N^1H^3(Y,\mathbb Q)=0$。如第 73 份第 3 节，再用 AJ 的挠单射和代数等价子群的可除性，得到 $\mathrm{CH}^2(Y)_{{\rm hom},{\rm tors}}\simeq G$。本页没有计算一般 $d\ge5$ 时所有非挠循环的 AJ 值。

**交叉核对。** 同组还指出，在充分高次时，同一八重数消去可从已得的有限生成 AJ 全像及 Chow 群截面直接读出。这里借用相同的加权几何输入，证明的上界独立于 AJ 全像。对一般 $X$，没有将所有第四次挠类假定为除子上挠类的 Gysin 像。
