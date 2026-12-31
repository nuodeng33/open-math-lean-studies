# 泛点商的全部饱和方向有整不分歧代表

沿用[第 69 份](./69-cyclic-lattice.zh.md)。设
$$
     H_q=\ker\bigl(G^q\xrightarrow{\ \prod\ }G\bigr),\quad
     F=\mathbb C(Z)^{H_q},\quad
     Y\text{ 为 }F\text{ 的任一光滑射影模型}.
$$
取 $L_Y$ 为 $H^q(Y,\mathbb Z)$ 在 $H^q(F,\mathbb Z)$ 中的像。记 $U_Y=H^q_{\rm nr}(F,\mathbb Z)$ 为整 Betti 不分歧群，用全部素除子留数定义。Tate 扭转在复数域上可统一选取周期。这里 $L_Y\subset U_Y$，两个群皆无挠。对 $L_Y$ 使用不同的光滑射影模型结果相同，因为双有理图对应在开部是同构的图，两个方向均保留泛点像。

## 1　群环中的两个不同整格

对 $a=\sum_l a_l g^l\in A$，写
$$
     \Delta_q(a)=\sum_{j_1,\ldots,j_q}
                     a_{j_1+\cdots+j_q}\ g^{j_1}\otimes\cdots\otimes g^{j_q}.
$$
下标在 $\mathbb Z/N$ 内计算。$A^{\otimes q}$ 中的 $H_q$ 不变量恰是这样的表，因为 $H_q$ 的轨道恰是下标和相同的纤维。逐份求增广皆为零等价于属于 $I^{\otimes q}$，用整直和分裂 $A=\mathbb Z\cdot1\oplus I$ 即可核对。这对 $\Delta_q(a)$ 恰好要求 $a\in I$。于是
$$
              M^{H_q}\simeq I^{\oplus h}.
$$
固定第 69 份的各组边坐标后，以 $\Delta_q$ 作此认同。这里的理想幂 $I^k$ 总是在同一个 $A$ 内相乘，不是张量幂。

对简单张量作轨道和，得到
$$
   \sum_{\sigma\in H_q}\sigma(a_1\otimes\cdots\otimes a_q)
                    =\Delta_q(a_1\cdots a_q).
$$
故从 $M$ 通过轨道和直接到达的整格为 $(I^q)^{\oplus h}$。在 $I$ 上乘 $u$ 是单射，因为 $\operatorname{ann}_A(u)=\mathbb ZJ$ 且 $I\cap\mathbb ZJ=0$。又 $J-N\in I$，$JI=0$，所以 $NI\subset I^2$，逐次有 $N^{q-1}I\subset I^q$。

## 2　构造整代表，不除覆盖次数

取 $U=\prod U_i$，$Z^\circ=\prod C_i^\circ$，$W=Z^\circ/H_q$。这是 $U$ 上的有限 étale 循环覆盖，其方程为 $z^N=\prod h_i(x_i)$。$U$ 取第 69 份的楔和图乘积。各提升顶胞腔由所选边及甲板编号确定，顶次数任意余链自动闭。给每份图先取第 69 份的边换基，乘积模型作相应的逐因子换基。每个负号边只乘以一个带号甲板平移，故在 $W$ 上也有同一换基，拉回按 $\Delta_q$，迹按群环乘法。

更具体地，固定一组索引，每份都从第 69 份式 (2) 的 $b_i-2$ 个边坐标中选一条。在 $W$ 上给这一乘积胞腔的全部提升赋系数 $a\in I$，其余顶胞腔赋零，得一份整类 $\lambda(a)$。向上拉到 $Z^\circ$，顶余链恰为 $\Delta_q(a)$。它按第 1 节可写成 $I^{\otimes q}$ 中整简单张量的和，故上方类来自 $M$ 的相应整向量。反过来，$a\in I^q$ 时写成若干 $a_1\cdots a_q$ 之和，各 $a_i\in I$。同一组边上放 $a_i$，第 69 份式 (2) 给出每条紧曲线上的实际整上同调类。乘积后沿 $Z^\circ\to W$ 的迹正给 $\lambda(a)$，因为给定编号和的所有系数求和就是群环卷积。取有理商映射 $Z\dashrightarrow Y$ 的闭图整对应，故 $\lambda(a)$ 的泛点像属于 $L_Y$。仅需在该图为有限 étale 映射图的稠密开部上比较。

对任意 $a\in I$，前节给 $N^{q-1}\lambda(a)_\eta\in L_Y$。所有素除子留数值都在低一次的整函数域 Betti 群中，该群无挠，故 $\lambda(a)_\eta$ 本身已属 $U_Y$。这里直接构造了一个整数向量，先清倍数只为核对留数。不能单凭 $\Delta_q(a)$ 在有理数上不变就断言它有整不分歧原像。

## 3　没有更多饱和方向

整泛点拉回
$$
           \rho^*:H^q(F,\mathbb Z)\to H^q(\mathbb C(Z),\mathbb Z)
$$
单射，因为迹复合为 $N^{q-1}$ 倍，整泛点无挠。拉回每份 $L_Y$ 向量，使用闭图对应得到 $H^q(Z,\mathbb Z)$ 中的向量。其泛点像在 $M^{H_q}$ 内。若 $w\in U_Y$ 有非零整数倍属于 $L_Y$，由第 69 份的泛点饱和，$\rho^*w$ 也在 $M^{H_q}$ 内。前一节给出全部此类向量，故
$$
       \rho^*(L_Y^{\rm sat})=M^{H_q}\simeq I^{\oplus h},\qquad
       (U_Y/L_Y)_{\rm tors}
             \simeq I^{\oplus h}/\rho^*(L_Y).                        \tag{1}
$$
这里饱和取在 $U_Y$ 中。下一步计算真正的全局像格。它通常严格大于只从整曲线乘积作一次迹得到的 $(I^q)^{\oplus h}$。

[两份曲线的整下降](./71-cyclic-surface.zh.md)
