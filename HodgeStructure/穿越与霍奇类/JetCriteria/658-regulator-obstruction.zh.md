# 闭链推前前的缺口只记一枚较低权的代数类

取 [655](./655-regulator-proper.zh.md) 的条件，以下另要求 $\alpha$ 所代表的类有理。设全部 $W_i$ 都在同一份射影闭集 $Y\subset X$ 内，$\dim Y\le p+1$，并能取一闭集 $\Sigma\subset Y$，$\dim\Sigma\le p-1$，其外光滑。可取任何纯维 $p+1$ 的正规簇。取一份射影解消 $\rho:\widetilde Y\to Y$，在 $\Sigma$ 外不变，$E=\rho^{-1}\Sigma$ 约化为简单正规交叉除子。记 $\iota:E\hookrightarrow\widetilde Y$，$j:\widetilde Y\to X$。设
$$
     K_Y=\ker\big(A_{p-1}(E)\xrightarrow{(\iota_*,\rho_*)}
                H_{2p-2}(\widetilde Y,\mathbf Q)\oplus
                H_{2p-2}(\Sigma,\mathbf Q)\big),
$$
$A_{p-1}$ 表示 $\mathbf Q$ 上的代数循环同调像。

**结论。** 所有支撑在 $Y$ 的给定函数闭链的实调节子配对，都经过 $K_Y$ 上的同一实值线性泛函。特别有
$$
       K_Y=0\quad\Longrightarrow\quad R_\alpha(\xi)=0 .
$$
且 $K_Y$ 自然包含在 $H_{2p-1}(Y)$ 的权 $-2p+2$ 商内。因而若 $H^{2p-1}(Y)$ 纯，或其 $\operatorname{Gr}^W_{2p-2}$ 没有有理 $(p-1,p-1)$ 类，均得零。

## 一　缺口的实际代表

在 $\widetilde Y$ 上取各严格变换 $\widetilde W_i$ 及原来的函数，记
$$
                    z=\sum_i\operatorname{div}_{\widetilde W_i} f_i .
$$
沿解消在 $\Sigma$ 外是同构，故 $z$ 支撑在 $E$。其推到 $\Sigma$ 为零，因为其推到 $Y$ 逐分量为零。它在 $\widetilde Y$ 上是主除子之和，故 $[z]\in K_Y$。

由主册 1816 第二节，$j^*\alpha$ 的上同调类为零。具体地，在 $p+1$ 维分量上，用硬 Lefschetz 写成 $h^{p-1}\beta$，$\beta$ 是有理 $(1,1)$ 类；以 $h$ 及 $\beta$ 各作一次除子测试，由 (655.1) 两次皆零，Hodge 指数定理给 $\beta=0$。在整流形上可取光滑实 $(p-1,p-1)$ 形式 $u$，使 $dd^c u=j^*\alpha$，归一 $dd^c\log|f|=[\operatorname{div}f]$。由 Poincaré–Lelong
$$
                      R_\alpha(\xi)=\int_z u.                          \tag{1}
$$
可再逐项解消 $\widetilde W_i$ 来检验。对任一分量 $E_i$，有 $dd^c(u|_{E_i})=0$ 作为形式，因为映到维数至多 $p-1$ 的簇。

## 二　只解除同调关系就够用

若 $z$ 的同调类在 $E$ 上为零，把它按支撑分配到各 $E_i$。最低权、闭并 Mayer–Vietoris 与严格性给出右正合列
$$
       \bigoplus_{i<j} H_{2p-2}(E_i\cap E_j)
             \longrightarrow\bigoplus_i H_{2p-2}(E_i)
             \longrightarrow W_{-2p+2}H_{2p-2}(E)\to0 .
$$
两集情形下一项权至少 $-2p+3$，故成立；逐步合并时只须将相交处的最低权提升到各两两交，再消去原有关系。每份两两交至多 $p-1$ 维，所列同调仅由顶次基本类产生。于是可将若干交分量按两个相反重数分到两端，使各 $E_i$ 上的循环分别同调为零。它们对 $u$ 的积分总和不变。再在每个光滑 $E_i$ 上用流版 $\partial\bar\partial$ 引理，这些同调零循环对 $u|_{E_i}$ 的积分全为零。

故 (1) 只依赖 $[z]$ 在 $E$ 的同调类。对任意 $K_Y$ 中的元素亦可如此积分，更改 $u$ 的差在 $\widetilde Y$ 上 $dd^c$ 闭，而 $[z]$ 在 $\widetilde Y$ 上同调零，故无影响。这里仅说明给定循环表达的读数经 $K_Y$；不同表达本身不必在 $K_Y$ 上给同一点。

最后用解消方块的正合列
$$
 H_{2p-1}(\widetilde Y)\oplus H_{2p-1}(\Sigma)
 \longrightarrow H_{2p-1}(Y)
 \longrightarrow H_{2p-2}(E)
 \longrightarrow H_{2p-2}(\widetilde Y)\oplus H_{2p-2}(\Sigma).
$$
它也可由两对相对同调相同的闭开序列得到，均为混合霍奇结构。左端第一项纯权 $-2p+1$，第二项零。取权 $-2p+2$ 的分次，正给 $K_Y$ 的所述包含。对偶纯可极化，故无有理对应型别时 $K_Y$ 为零。
