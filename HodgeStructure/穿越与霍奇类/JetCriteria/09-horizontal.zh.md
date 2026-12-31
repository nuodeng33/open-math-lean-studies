# 算术水平性何时恰好给出原簇上的绝对滤过提升

以下不要求中间次数。取任意光滑射影 $X/\mathbb C$，$\alpha\in F^aH^b_{\mathrm{dR}}(X/\mathbb C)$。记 $\nabla_X$ 为相对 $\mathbb C/\mathbb Q$ 的算术 Gauss–Manin 联络。结论是
$$
 \boxed{\quad\alpha\in\operatorname{im}
 [H^b(F^aD_\mathbb Q(X))\to F^a H^b_{\mathrm{dR}}(X/\mathbb C)]
 \iff \nabla_X\alpha=0 .\quad} \tag{1}
$$
这里左侧是原簇 $X$ 的**绝对滤过复形**，既没有要求是 $K_0$ 类，也没有要求在截面上为零。

## 1　充分性用整体不变循环

必要性为按底微分数过滤的第一次连接，见[第 2 份](./02-relative.zh.md)。反向，将 $X$ 及 $\alpha$ 在 $\overline{\mathbb Q}$ 上的某个有限生成子域 $K$ 上同时定义。写 $K=\overline{\mathbb Q}(S)$，其中 $S$ 光滑几何整。缩小 $S$ 后得到光滑射影族 $f:\mathcal X\to S$ 和相对 de Rham 丛 $F^a\mathcal H^b$ 的代数截面 $s$。因 $\Omega^1_{K/\overline{\mathbb Q}}\otimes_K\mathbb C\hookrightarrow\Omega^1_{\mathbb C/\mathbb Q}$ 单射，$\nabla_X\alpha=0$ 给出 $s$ 在泛点水平，故在整个开集水平。

取 $s_0\in S(\overline{\mathbb Q})$ 以及 $\mathcal X$ 在 $\overline{\mathbb Q}$ 上的一个光滑射影紧化 $\overline{\mathcal X}$。在基变换到复数后，$s(s_0)$ 为单值不变类。由 Deligne 整体不变循环定理它来自 $H^b(\overline{\mathcal X})$。限制是纯霍奇结构态射，对滤过严格，故可以取原像在 $F^a$。这是 $\overline{\mathbb Q}$ 上 de Rham 向量空间之间的线性求解，目标 $s(s_0)$ 也在该域上，故可在该域上取 $\beta\in F^a H^b_{\mathrm{dR}}(\overline{\mathcal X}/\overline{\mathbb Q})$。由水平截面的唯一性，$\beta$ 在每条纤维的限制正是 $s$。

由于 $\overline{\mathbb Q}/\mathbb Q$ 代数可分，$\beta$ 是绝对滤过类。沿 $X\to\overline{\mathcal X}$ 作绝对拉回给出 (1)。该思路与 [Voisin 的整体不变循环归约](https://arxiv.org/abs/math/0605766) 同源，未将其当作新的数域归约定理。

整体不变循环的这一步没有直接处理光滑射影对的混合霍奇结构。本文不主张对应的混合版充分性。对 $(X,B)$ 的相对 $K$ 问题只使用第 2 份的有限复形计算。

## 2　对有理霍奇输入的精确量词

设 $b=2a$，$\alpha$ 为 Betti $\mathbb Q(a)$ 的有理霍奇类。则 (1) 还等价于
$$
 \forall\sigma\in\operatorname{Aut}(\mathbb C/\overline{\mathbb Q}),
 \quad \sigma(\alpha)\text{ 在 }X^\sigma\text{ 上为 Betti }\mathbb Q(a)\text{ 类}.
 \tag{2}
$$
共轭取在 de Rham 坐标上。$F^a$ 由代数构造保持，故右侧已保证霍奇型。若水平，沿 $S(\mathbb C)$ 的解析平行移动从给定复点传播 Betti 有理性。所有 (2) 的点均在这同一族中。

反向，取第 1 节的铺开，但暂不假设水平。$S(\mathbb C)$ 中对 $\overline{\mathbb Q}$ 泛的点互为域自同构的共轭，因为它们给同一个有限生成函数域的嵌入且可延拓。这些点的补为可数个真闭代数子集之并。在一个可平凡化局部系统的小球上，$s$ 是全纯映射，在上述泛点只取可数多个有理向量值。若没有任何一个值的原像含开集，小球就成为可数个无内点闭集之并，违反 Baire 定理。故 $s$ 水平，由代数性传播到泛点。

只固定 $\overline{\mathbb Q}$ 的自同构是重要限制，未控制非平凡作用于代数数的共轭。若 $X$ 本身在 $\overline{\mathbb Q}$ 上有定义，(1) 对单个 $\alpha$ 仅要求其 de Rham 坐标在 $\overline{\mathbb Q}$ 中，没有由此证明每一个有理霍奇类都满足这一点。

## 3　对原问题的意义

若 $b=2a$ 且输入 Betti 有理，沿第 1 节在 $s_0$ 得到的类是有理霍奇类。取光滑射影紧化上限制核的极化正交补，便可将它提升为紧化上的有理霍奇类。若已知所有 $\overline{\mathbb Q}$ 上光滑射影簇的有理霍奇猜想，则该紧化上的类代数，原类也代数。若输入只给复系数而无 Betti 有理性，则不可作这个推论。

[第 3 份](./03-generic.zh.md)给出 $\nabla_X\alpha=0$ 但一般截面相对 $K_0$ 提升失败的具体例子。[第 8 份](./08-trace-on-cycles.zh.md)则表明，在一般高次截面上允许任意约化部分时，实际 $K_0$ 实现要求原方向代数。在给定的 $X$ 上把原簇的绝对滤过提升无条件升级为这样的截面虚类，仍需新的代数实现定理。
