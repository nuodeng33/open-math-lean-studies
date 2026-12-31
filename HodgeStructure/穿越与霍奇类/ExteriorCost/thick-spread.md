# 单张足够厚的截面把指定的有理类送回代数数模型

这页不要求原簇有代数数模型。设 $X$ 光滑连通复射影，$n=2p\ge4$，$L$ 很丰沛。令 $\alpha\in H^{2p}(X,\mathbb Q(p))$ 为有理霍奇类，$e$ 为其在 $H^p(X,\Omega_X^p)$ 的普通分次。设 $B\in|L^d|$ 是**任一**复成员，$d$ 足够大，并有某个 $m$ 和一份实际有理丛差满足
$$
                      m(p-1)\ge n+1,\qquad j_B(\xi)=e,\quad
                         \xi\in K_0(mB)_\mathbb Q.                   \tag{1}
$$
不要求 $B$ 在某个预选域上定义，不要求约化为零，不要求 $\alpha$ 的完整 de Rham 向量预有绝对提升。

**结论。** 有一张光滑射影 $Y/\overline{\mathbb Q}$、态射 $i:X\to Y_\mathbb C$，以及 $\beta\in H^{2p}(Y_\mathbb C,\mathbb Q(p))$ 满足
$$
 \beta\text{ 为有理霍奇类},\qquad i^*\beta=\alpha,\qquad
     \mathrm{gr}_F^p\beta\in H^p(Y,\Omega^p_{Y/\overline{\mathbb Q}}).
                                                                    \tag{2}
$$
$Y$ 的维数可以高于 $n$。此处只要求 $\beta$ 的普通分次在代数数域内。构造不假定标准猜想或变分霍奇猜想。

## 一　普通分次不必先选出自己的水平代表

在[读数的定义域](./field-of-readings.md)第一节，改用绝对微分和完整的 $[p,n+1]$ 截断。模去 $\mathcal I^{n+2-j}$ 的有限商仍给同构，因为 $m(p-1)\ge n+1$。因第 $n+2$ 项及更高项不影响第 $n$ 次超上同调，有
$$
 b\in\mathbb H^n(X,\Omega^{\ge p}_{X/\mathbb Q}),\qquad
 y=b|_{\mathbb C}\in F^pH^n_{\rm dR}(X/\mathbb C),\qquad
                    \mathrm{gr}^p_F y=e .
$$
这里 $b|_{\mathbb C}$ 表示忘到相对 $\mathbb C$ 的微分。$y$ 由算术 Gauss–Manin 联络杀掉，见主册 JetCriteria 第 9 份。一般不能从 $\mathrm{gr}^p_F y=e$ 宣称 $y$ 就是 $\alpha$ 的完整 de Rham 代表。

将 $(X,L,y)$ 同时在 $\overline{\mathbb Q}$ 上有限生成域铺开得光滑射影族 $\mathcal X\to S$。取 $S$ 光滑连通，取 $Y$ 为 $\mathcal X$ 在 $\overline{\mathbb Q}$ 上的光滑射影紧化。原来的 $X$ 是某一复点 $s$ 的纤维。和 JetCriteria 第 9 份同样，由联络的相容性和域微分单射，$y$ 在缩小后的底上是 $F^p$ 的代数水平截面。本来给定的复点相对这个定义模型为泛点，故可以保留。取 $s_0\in S(\overline{\mathbb Q})$，此时 $y_{s_0}$ 在代数数上有定义。

## 二　一起保留有理性和代数数分次

记 $I_t$ 为
$$
  f_t=i_t^*:H^n(Y_\mathbb C,\mathbb Q)\longrightarrow
                                H^n(\mathcal X_t,\mathbb Q)
$$
的像。它是有理子霍奇结构，且各纤维的这些像组成一份常局部系统。由 Deligne 整体不变循环定理，$y_s$ 属于 $I_{s,\mathbb C}$。因 $y_s$ 的 $(p,p)$ 分量正是 $\alpha$，子霍奇结构的分解保证 $\alpha\in I_s$，这里同时用了它的 Betti 有理性。取一份 $Y_\mathbb C$ 上的有理霍奇原像，沿整族限制得到有理平坦截面 $\alpha_t$。这是纯可极化霍奇结构半单性，尚未要求原像有代数数分次。

在 $t=s$ 处有 $y_s-\alpha_s\in F^{p+1}I_{s,\mathbb C}$。这一条在全底都成立。确实由严格性，可先在 $F^{p+1}H^n(Y_\mathbb C)$ 中为该差选一份复原像。它的所有纤维限制都在 $F^{p+1}$ 内，作为平坦截面在一处与差相同便处处相同。因此
$$
                    \mathrm{gr}^p_F\alpha_{s_0}
                       =\mathrm{gr}^p_F y_{s_0}
                \quad\text{有代数数坐标}.                            \tag{3}
$$

最后一步在 $s_0$ 做。给 $H^n(Y)$ 和 $H^n(\mathcal X_{s_0})$ 都用各自定义在代数数上的丰沛类选 Lefschetz 极化。两份极化的分次配对均在代数数上定义。具体地，按本原直和逐项用丰沛类的幂、杯积、顶次迹及标准有理符号，直和投影只用求这些算子的核及有限维矩阵求逆。这里无需以代数对应实现逆 Lefschetz。已归一的顶次迹可用丰沛类最高幂固定。两端权相同，作极化伴随时 Tate 因子一致。

令 $f=f_{s_0}$，$f^\dagger$ 为极化伴随。$ff^\dagger$ 在 $I_{s_0}$ 上可逆，因为 $\ker f$ 与 $\operatorname{im} f$ 均为可极化子结构，正交直和分解成立。因此
$$
                 \beta=f^\dagger
                    (ff^\dagger|_{I_{s_0}})^{-1}\alpha_{s_0}
$$
是有理霍奇类。$f$ 及两端极化在各分次上的矩阵都在代数数上，故此右逆在第 $p$ 分次也是代数数线性。结合 (3) 得到 $\beta$ 的所需坐标。其限制在 $s_0$ 给 $\alpha_{s_0}$，沿底平坦，故在 $s$ 给原 $\alpha$，证明 (2)。

## 三　两个独立的存在问题

于是一般有理霍奇猜想等价于下列两项同时为真。

1. 任意光滑复射影 $2p$ 维簇上，每个本原有理 $(p,p)$ 类，在一张可自行选择的充分高次成员上，存在一份满足 (1) 的实际虚类。$p\ge2$。无需同时比较许多不同的截面。
2. 对任意维数的光滑射影 $\overline{\mathbb Q}$ 模型，普通分次在代数数域内的每个有理霍奇类均代数。

正向取环境虚类限制即可。反向在中间本原次数利用 (2)，再由代数循环沿光滑簇之间的态射拉回。一般维数和余维按主册 1262 的超平面平均及余维归纳。第二项中特意允许 $Y$ 任意维数，不能仅由第一步的 $X$ 是中间维数就给 $Y$ 加上同一约束。

第一项在已有代数数模型及代数数分次时由主册 1301 给出，但对一般复簇还缺这类单点输入。第二项也未证明。此处没有要求完整绝对同调等于目标的拓扑类，亦没有将这两条未证的存在性视为已解决的情形。
