# 三曲线商的 Brauer 群消失与全部余维二 Chow 挠元

取[第 73 份](./73-cyclic-griffiths.zh.md)的三份独立很一般标记和 $N\ge2$。本页手证
$$
                         \operatorname{Br}(Y)=0
$$
对该函数域的每一份光滑射影模型都成立。这里及以下 Brauer 群取 étale $\mathbb G_m$ 二次群的挠部。于是每个模型的整 Betti 群均无挠，并且对第 73 份第 2 节中三次上同调取最小秩的那个模型，
$$
               \boxed{\ \mathrm{CH}^2(Y)_{\rm tors}
                                    \simeq(\mathbb Z/N)^h.\ }        \tag{1}
$$
这比只知道同调零的 Chow 挠元多排除了一种来源。不同光滑模型的整个 Chow 挠部不必相同，例如吹起一条有正亏格的曲线可以改变它。

## 1　先两份曲线作商，剩余群对 Picard 的作用平凡

设 $S$ 为[第 71 份](./71-cyclic-surface.zh.md)的光滑射影曲面，$\sigma$ 为剩余循环作用，$C=C_3$。先证
$$
                   \operatorname{Pic}(S)\text{ 为自由格且 }\sigma
                       \text{ 在该格上恒等}.
$$
$S$ 单连通，所以 $\operatorname{Pic}^0=0$，第一陈类把 Picard 群嵌入无挠的 $H^2(S,\mathbb Z)$。取任意除子类。经 $C_1\times C_2\dashrightarrow S$ 的图拉回仍为代数类，泛点限制为零。由[第 69 份](./69-cyclic-lattice.zh.md)对前两份曲线的泛点单射，拉回的 $H^1\otimes H^1$ 分量必须为零。此处只须针对二曲线参数排除坏集，在三曲线的乘积参数中可同时做到。

其余两份单点分量受循环平移不变。第 71 份已证明完整拉回的有理核由例外链给出，各分量被剩余作用固定。因而 $(\sigma-1)$ 把 Picard 群有理化送到固定空间内。它的像又落在循环范数核中，交为零。无挠性使 $\sigma$ 在整格上也为恒等。这里没有把 $S$ 的全部二次上同调都假定为代数。

## 2　第三份分歧点截面杀掉几何 Brauer 分量

令 $Y'$ 为 $(S\times C)/\langle(\sigma,g^{-1})\rangle$ 的一份光滑射影解消，只在奇异部作修改。由[光滑射影 Brauer 群的双有理不变性、纯性及 Kummer 列](https://people.maths.bris.ac.uk/~matyd/DE/Skorobogatov.pdf#page=8)，可在 $Y'$ 检查。任一 $b\in\operatorname{Br}(Y')$ 经有理商映射给 $S\times C$ 上的一份 $b'$。光滑源到适当目标的有理映射在源的余维一处有定义，故拉回的开部类在光滑源上唯一延拓。也可以先解消图再用双有理不变性。

选 $C$ 上任一全分歧点 $c$。在 $S\times\{c\}$ 的一般点，$\sigma$ 的稳定子平凡，商映射在这里光滑自由。该截面到 $Y'$ 的有理映射经过 $S/\langle\sigma\rangle$，后者的函数域是 $\mathbb C(x_1,x_2)$。所以 $b'$ 在这一截面上的限制来自一张有理曲面的 Brauer 群，必为零。只需在截面的稠密开部核对此关系，再用光滑簇到函数域的 Brauer 单射即可。

另一方面，限制 $\operatorname{Br}(S\times C)\to\operatorname{Br}(S)$ 本身为同构。对每个 $m$ 用 Kummer 列。$H^1(S,\mathbb Z/m)=0$ 且整上同调无挠，故二次有限系数群只含两个因子自身的二次群。曲线项由任意一点生成，在 Brauer 群中为零，其余全部从 $S$ 拉回。截面检验于是给 $b'=0$。

## 3　泛纤维下降没有剩余项

投影到第三条曲线的商 $\mathbb P^1$，令 $K=\mathbb C(x_3)$。光滑射影泛纤维 $T$ 在 $\mathbb C(C)$ 上同构于 $S$ 的常值换底。由第 2 节，$b|_T$ 在这份扩域上已为零，故属于 $\operatorname{Br}_1(T)$。因为 $\operatorname{Pic}^0(S)=0$，代数闭扩域不会增加任何线丛的几何类别。于是 $\operatorname{Pic}(\overline T)$ 为第 1 节的同一自由格，Galois 作用通过 $\sigma$ 的幂，因而平凡。连续同态从紧群到离散无挠格的像为零，所以
$$
              H^1(K,\operatorname{Pic}(\overline T))=0.
$$
由 Tsen 定理 $\operatorname{Br}(K)=0$，再用 [Hochschild–Serre 低次正合列](https://www.imo.universite-paris-saclay.fr/~jean-louis.colliot-thelene/lectures_JLCT_AWS_2015.pdf#page=19)
$$
                \operatorname{Br}(K)\to\operatorname{Br}_1(T)
                       \to H^1(K,\operatorname{Pic}(\overline T))
$$
得 $b|_T=0$。这将 $b$ 在函数域上消掉，故 $b=0$。

## 4　返回整拓扑与 Chow

由[第 75 份](./75-cyclic-prescribed.zh.md)的曲面纤维化论证，$Y'$ 单连通，同一结论对任意光滑射影双有理模型成立。指数列和复比较给 $\operatorname{Br}(Y)$ 到 $H^3(Y,\mathbb Z)_{\rm tors}$ 的满射。具体一个三次挠类到 $H^3(\mathcal O_Y)$ 必为零，故有一份 $H^2(\mathcal O_Y^\times)$ 原像。该原像的适当倍数来自可除的 $H^2(\mathcal O_Y)$，把这一倍数在源中除回去调整原像，可令原像也为挠。由有限 Kummer 比较，即来自 Brauer 群。故三次群无挠。Poincaré 对偶和泛系数定理使四次群也无挠，余下各次由单连通和对偶即知。

因此任何 Chow 挠元到整四次 Betti 群都为零。对第 73 份的选定模型，(1) 随即成立。这里用的是完整的三曲线商和很一般性，不把同一结论外推到每个具有相同剩余群的曲面族。
