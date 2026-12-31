# 同一份直接和构造也控制全部 Chow 挠元

[第 74 份](./74-cyclic-sum.zh.md)的三维直接和可与余维二的 Bloch 挠映射合用。以下手证给出另一层结论。对任意单连通光滑复射影三维簇 $X_1,\ldots,X_k$，可以在同一张单连通光滑复射影三维簇 $Y$ 上同时有
$$
 \begin{aligned}
    \bigoplus_i \mathrm{CH}^2(X_i)_{\rm tors}
                   &\xrightarrow{\sim}\mathrm{CH}^2(Y)_{\rm tors},\\
    \bigoplus_i\operatorname{Griff}^2(X_i)_{\rm tors}
                   &\xrightarrow{\sim}\operatorname{Griff}^2(Y)_{\rm tors}.
 \end{aligned}                                                      \tag{1}
$$
第一行另可不要求所选完全交的次数同余。区别在于它计算所有 Chow 挠元，而第二行需要处理整 Betti 同调为零的条件。群同构是经对应的上同调描述给出；没有额外使用未经核对的整 Chow 关系。

## 1　$H^3$ 的所有系数

令 $P=\prod_i X_i$。因 $H_1(X_i,\mathbb Z)=0$ 且各簇连通，整 Künneth 同调给
$$
              H_j(P,\mathbb Z)=\bigoplus_i H_j(X_i,\mathbb Z)
                         \qquad(j=2,3).
$$
故由泛系数列及其自然性，对任意阿贝尔群 $A$ 都有
$$
            H^3(P,A)=\bigoplus_i H^3(X_i,A).
$$
如第 74 份那样取很一般完全交 $i:Y\to P$，最后一份丛为足够高的幂，限制到先切出的四维簇上为完整系，且幂指数至少五。对固定可数系数群 $A$，有
$$
             N^1H^3(Y,A)=\bigoplus_j f_j^*N^1H^3(X_j,A),
                     \qquad f_j=\operatorname{pr}_j\circ i.        \tag{2}
$$
包含于环境由[第 63 份](../PeriodTest/63-coniveau.zh.md)和普通弱 Lefschetz。若环境的一个和在 $Y$ 上有真支撑，第 74 份第 2 节令中心退化包含一份指定 $X_j$，紧 CW 复形的同伦搬运与系数无关，故每份在原有 $X_j$ 上也有真支撑。反向由 $f_j$ 支配及取支撑的逆像。直和性是有限次和一般系数的弱 Lefschetz 单射。可数条件用于同时排除所有待铺开的参数坏集。$A=\mathbb Q/\mathbb Z$、$\mathbb Z$ 和全部有限循环群可在同一个参数点选取。

## 2　改到全部 Chow 挠元

按 [Alexandrou–Schreieder 定理 1.1、引理 4.5](https://doi.org/10.1017/fms.2023.51)，复光滑射影簇 $V$ 上每个素数 $\ell$ 给
$$
       \mathrm{CH}^2(V)[\ell^\infty]
               \ \simeq\ N^1H^3(V,\mathbb Q_\ell/\mathbb Z_\ell(2)).
$$
在代数闭域的光滑射影情形，原文的额外商群为零。逐个有限系数作 étale 比较并取极限，得同一公式的 Betti 版本。对素数分量求直和，由 (2) 得 (1) 第一行。取第 74 份的同余条件后第二行同时成立。若预先吹起一点，以使三次顶交余一，普通 Chow 吹起公式表明这只为余维二 Chow 群多添一个自由整坐标，故不改变第一行。

## 3　示例与边界

用[第 77 份](./77-cyclic-brauer.zh.md)中三次秩最小的模型作各份输入，可以令 (1) 两行同时等于 $\bigoplus_i(\mathbb Z/N_i)^{h_i}$，并且所得 $Y$ 的整 Betti 群无挠。这里 $H_2(Y)$ 由弱 Lefschetz 同构来自各份输入的二次同调直和以及可选的吹点新自由坐标，故无挠。再用三维 Poincaré 对偶与泛系数定理即可。中间雅可比通常多出截面自身的变动部分，不能由原有每份的 AJ 挠像推出 $Y$ 的整个 $J^2(Y)[2]$ 都能实现。
