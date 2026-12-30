# 163　补集只用 c 张仿射片时，高权整类能否留在同一支撑

设 X 为光滑拟射影复代数簇，维数 d。令 $X_A$ 为一个局部 Artin 复代数上的拟射影平坦变形，特殊纤维 X。令 $W\subset X$ 闭，余维至少 c，$1\le c\le d$。记 $U=X\setminus W$，对应开子概形为 $U_A$。假设 U 可以由至多 c 个仿射开集覆盖。另假设
$$
        \operatorname{im}\big(K_1(X)\xrightarrow{\partial_X}
                         K_0(X_A,X)\big)
                 \quad\text{是有理向量子空间}.                       \tag{1}
$$
在[第 232 份](../232-带号整类的唯一提升.md)中，已经对该处的特殊中心与任意相关 Artin 底证明了 (1)。

取 $x_A\in K_0(X_A)$，其中央类限制到 U 为零。写 $\psi=\psi^2$ 为第二 Adams 操作。假定
$$
                 \prod_{j=c}^d(\psi-2^j)x_A=0
                                     \quad\text{于 }K_0(X_A)_\mathbb Q .
                                                                    \tag{2}
$$
**结论。** $x_A$ 在 $U_A$ 上整系数即为零，因此来自 $K_0^W(X_A)$。不加 (1) 也有同一有理结论。

## 一　开部幂零相对群只见较低权

使用相对、带支撑的 Adams 操作及其与长正合列和限制的相容性，见 [Levine 推论 5.6 和第 7 节开头](https://www.esaga.uni-due.de/f/marc.levine/publ/LambdaOps.pdf#page=33)。在仿射开片上尤其要区分普通循环同调和负循环同调的权。

在 U 的仿射开部及其全部有限交上，相应加厚仍仿射。写环满射为 $B\to B/I$，I 幂零。$B/I$ 光滑，故有复代数截面。相对群 $K_j(B,I)$ 是绝对群中相应的核，$j=0$ 时为零，$j>0$ 时是有理向量空间。按 [Cortiñas–Haesemeyer–Weibel 的附录 A 定理 A.1 及定理 6.1](https://sites.math.rutgers.edu/~weibel/archive/papers-dir/chwinf.pdf#page=24)，$K_j^{(i)}(B,I)$ 对应于 $HC_{j-1}^{(i-1)}(B,I)$。采用关于 $\mathbb Q$ 的普通循环同调。因有截面，相对群是绝对群的直和项，后者在下标 $j-1$ 的 Hodge 分量只可能为 $0,\ldots,j-1$。这也可由标准 Hochschild 链的 Hodge 分解及普通循环的 Connes 正合列得到。故此处 Adams 权只在 $1,\ldots,j$。

用相对 K 的 Mayer–Vietoris 对仿射覆盖数 b 归纳。对于 $K_j(U_A,U)$，$j\ge0$，只可能有 $1,\ldots,j+b-1$ 这些广义权。确实并最后一片时，交集仍可用 $b-1$ 张仿射片覆盖，交集只须计算到 $j+1$。正合列使得新群由前面几群的子商作扩张即可。这里“只可能”是指相应特征根的有限乘积的某次幂在群上为零，不需假设下降后自动半单。相对群本身是有理向量空间，可用同一归纳，或按[第 196 份第四节](../196-所有方向的有限阶虚类同时唯一.md)作幂零比较。特别地，
$$
             K_0(U_A,U)\quad\text{上 }\psi\text{ 的广义权均小于 }c .         \tag{3}
$$

由相对正合列，$x_A|_{U_A}$ 属于 (3) 的像。其有理化同时被两份互素多项式消掉，故为零。以下说明为什么在 (1) 下不会剩下挠。

## 二　中央支撑群没有较低权

中央光滑，故 $K_0^W(X)=G_0(W)$。按支撑在 X 中的余维过滤。第 j 级模下一级由余维 j 的整子簇结构层生成；在泛点取长度可见。$\psi$ 在此商上为乘 $2^j$。具体地，对每份这样的结构层，可在子簇泛点的开邻域把它写成 j 条正则方程的 Koszul 类。单方程的带支撑类是补集上可逆函数的 $K_1$ 边界，第二 Adams 操作将该函数平方，边界就乘二。j 个因子的带支撑乘法给 $2^j$，余下的差由局部化支撑在该子簇的更高余维部分。带支撑操作的相容性亦见 [Gillet，K-theory and intersection theory](https://www.preschema.com/lecture-notes/intersection/gillet.pdf#page=46)。

因此
$$
                   p(\psi)=\prod_{j=c}^d(\psi-2^j)
$$
在 $K_0^W(X)_\mathbb Q$ 上为零，在 $K_0(U_A,U)$ 上则由 (3) 可逆。看中央局部化正合列
$$
      K_1(X)_\mathbb Q\longrightarrow K_1(U)_\mathbb Q
                       \longrightarrow K_0^W(X)_\mathbb Q .
$$
对任意 $y\in K_1(U)$，$p(\psi)y$ 在有理化以后来自 $K_1(X)_\mathbb Q$。令 $J_X$ 为 (1) 中的像限制到 $K_0(U_A,U)$ 后所得的子空间。由自然性，
$$
                        p(\psi)\partial_U y\in J_X .
$$

由于 $p(\psi)^{-1}$ 在 (3) 上可以用 $\psi$ 的有理多项式表示，而 $J_X$ 是 $\psi$ 稳定的有理向量子空间，故 $\partial_U y\in J_X$。另一方面，$J_X$ 按定义已经包含在**整群** $\partial_U K_1(U)$ 中，因 (1) 用的就是整群的像。所以
$$
                       \partial_U K_1(U)=J_X .
$$
因此
$$
      \ker(K_0(U_A)\to K_0(U))
                       \simeq K_0(U_A,U)/J_X
$$
是有理向量空间，无挠。第一节的有理消失即为整消失。最后在 $X_A$ 上用完美复形的局部化正合列，得到所述支撑类。

## 三　怎样验证高权条件

若中央 $x_0$ 来自 $K_0^W(X)$，上一节已给 $p(\psi)x_0=0$ 于有理群。若在 $X_A$ 上另有与 Adams 操作交换的有理投影，$x_A$ 在其像中，且投影像到中央的限制单射，则立即得 (2)。这正适用于[第 196 份](../196-所有方向的有限阶虚类同时唯一.md)的带号投影。没有使用相对群以外的任意 $K_0$ 的半单分解，也没有假设所有普通虚类的提升唯一。
