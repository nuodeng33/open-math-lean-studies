# 周期与大球二十一　从实际代数张量本身恢复它的正交群和有限部分

取任一复射影 K3 曲面 $S$，超越有理格 $T$，交型 $q$，$b=\dim_\mathbf Q T$。这次只用**已经有实际代数来源**的类建群。为每个 $j\ge0$ 取
$$
             D_j=T^{\otimes j}\cap\operatorname{Alg}^j(S^j)
                     \subseteq T^{\otimes j}.
$$
取所有 $D_j$ 的逐点稳定子
$$
             G\subseteq\operatorname O(T,q)
$$
为有理代数群。这一选择不把尚未证实的全实域霍奇端同态当作实际对应，也不要求 $G$ 连通。

## 一　实际像正好是不变量

先证
$$
                            D_j=(T^{\otimes j})^G.                     \tag{1}
$$
所用要点是主册 1503 的紧群逼近和一份明确的对偶相合。$T$ 的投影为代数，$\Gamma=q^{-1}\in T^{\otimes 2}$ 可由对角扣除单位、点及除子格取到。故 $D_j$ 的全体表对外乘、重排及任意两槽以 $q$ 收缩封闭，收缩正是同一曲面上两份位置沿对角拉回再积分。先选有限多个 $D_j$ 中的有理输入，把它们的逐点稳定子在正交群中切到 $G$，这是坐标环 Noether 性。再添 $\Gamma$，于是在一般线性群中也恰得 $G$。记这份有限输入的直和为 $s$，所在的张量空间直和为 $W$。

在 $T_\mathbf C$ 上用 Weil 算子 $C$ 给的正定 Hermitian 型
$$
                       (x,y)=-q(x,C\overline y).
$$
因 $T$ 在极化的本原部分，Hodge–Riemann 关系保证正定。若 $z\in D_j$，它是实的且 $C^{\otimes j}z=z$。所以在此 Hermitian 型下将 $\overline z$ 转成对偶张量，恰是用 $-q$ 逐槽降低指标所得。特别这一步只需原输入与 $q$，不需 $C$ 有代数来源。

以 $U$ 表此型的酉群，取任一 $w\in(T_\mathbf C^{\otimes j})^{G_\mathbf C}$。在紧轨道 $Us$ 上，$us\mapsto uw$ 单值连续。Stone–Weierstrass 给复坐标及其共轭的多项式一致逼近，再作酉平均得到等变逼近。按双次数极化，各项对应
$$
          W^{\otimes a}\otimes\overline W^{\otimes c}
                          \longrightarrow T_\mathbf C^{\otimes j}
$$
的酉等变线性算子。转共轭为对偶后，酉群在一般线性群中 Zariski 稠密，故适用一般线性群的张量不变量第一基本定理，见主册 1503 第二节。每项在 $s$ 处的值都在 $D_j\otimes\mathbf C$ 内。它是有限维闭子空间，故极限 $w$ 亦然。按有理线性代数下降得 (1)。同一证明还说明，只要由一组有理实际输入切出 $G$ 并含 $\Gamma$，就能由它们经上述有限操作得到全部 $D_j$。

## 二　全实域时逐块分类

若 $E=\operatorname{End}_{\rm Hdg}(T)$ 是 CM 域，由 [Varesco，推论 2.3](https://arxiv.org/pdf/2203.09778) 的结论，$D_j$ 已经是全部霍奇张量，二次输入足够。以下令 $E$ 是全实域，置 $r=\dim_E T$。按[同文第 2 节，特别引理 2.12 与定理 2.14 前的群分解](https://arxiv.org/pdf/2203.09778#page=11)，复化有正交分解
$$
              T_\mathbf C=\bigoplus_{\sigma:E\to\mathbf C}T_\sigma,
          \qquad H_\mathbf C=\prod_\sigma \operatorname{SO}(T_\sigma)
                                     \subseteq G_\mathbf C              \tag{2}
$$
其中 $H$ 为霍奇群，每块维数 $r$。有 $r\ge3$。若 $r=1$，群平凡不可能；若 $r=2$，每块二条特征线，使交换代数复维数至少 $2[E:\mathbf Q]$，与从 $E$ 伸标量的维数矛盾。

将 $\mathfrak{so}(T_\mathbf C)$ 按 (2) 作 $H_\mathbf C$ 模分解，除 $\operatorname{Lie}H_\mathbf C$ 外，恰为
$$
                           T_\sigma\otimes T_\tau\qquad(\sigma<\tau).
$$
每项不可约且彼此不同构，因为标准模不可约且所用非平凡因子集合不同。故 $\operatorname{Lie}G_\mathbf C$ 恰添其中若干整项。把添入的对连边。若 $\sigma,\tau,\upsilon$ 不同且有前后两边，以两边的斜算子取括号，
在共享的 $T_\tau$ 上取交型非零的两枚向量，即得跨首尾的斜算子，故有第三边。于是各连通块都是完全图。

由于这些分解在 $\overline{\mathbf Q}$ 上即可作出，而 $G$ 定义在有理数上，分组受 Galois 作用保持。嵌入集传递，故各组等大。记合并后的空间为 $W_1,\ldots,W_c$，各维 $d\ge r$，$cd=b$。在特征零由上述李代数与连通性得
$$
                        G_\mathbf C^0=\prod_{i=1}^c\operatorname{SO}(W_i).
$$
$G_\mathbf C$ 正规化它，故必将这些两两不同构、重数一的自然子模进行置换，并逐块等距。每一块选正交标准基后，整个块置换群模去上述连通群恰为
$$
          \{\pm1\}^c\rtimes\mathfrak S_c ,
$$
逐块用行列式给符号。于是 $G_\mathbf C$ 是其中某子群 $\Sigma$ 的完整逆像。

当 $c=1$ 仍容许 $G_\mathbf C=\operatorname{SO}(T_\mathbf C)$ 或 $\operatorname O(T_\mathbf C)$。当 $c>1$，有限部分还可能互换不同块。仅由这份论证不能给每块单独取实际投影，亦不将群中元素作为代数自对应使用。
