# 第七章　适当表示与三种同伦等价

原文取 [INTRINSIC](https://github.com/nuodeng33/open-math-lean-studies/blob/9cb4492429ef0e7cd4545874d4c7b2ac36c991f2/StructureCompetition/INTRINSIC.md)、[STABLE-CORE](https://github.com/nuodeng33/open-math-lean-studies/blob/9cb4492429ef0e7cd4545874d4c7b2ac36c991f2/StructureCompetition/STABLE-CORE.md) 和 [PROPER-CORE](https://github.com/nuodeng33/open-math-lean-studies/blob/9cb4492429ef0e7cd4545874d4c7b2ac36c991f2/StructureCompetition/PROPER-CORE.md)，固定研究提交 `9cb4492429ef0e7cd4545874d4c7b2ac36c991f2`。以下按原始参数的嵌入 $e:P\to E$ 和图 $\{(f(p),e(p)):p\in P\}$ 陈述，$E,Y$ 为有限维实赋范空间。

## 主结论

[ProperRealization](../StructureCompetition/Triangulation/ProperRealization.lean) 的 `StructureCompetition.Triangulation.proper_minimum_and_homotopies` 只输入 $e$ 是嵌入、图是半代数的、$f$ 连续。对于内在竞态的固定目标 $L=\overline{f(P)}$，输出一个有限高度规则和正整数 $N$。每个 $k\ge N$ 都给出同一个 [FullModel](../StructureCompetition/Intrinsic/PositiveModel.lean) 中的下列结论。

- 高度空间是 $P\times[0,1]$ 的相对闭半代数子集。投影 $q$ 适当，纤维是包含零的紧区间，允许退化。高度缩至零的同伦保持基点并固定零截面。
- 令 $M$ 为稳定核，$R$ 为稳健域。正高度部分 $Q^+$ 恰投到 $M$，其输出映射开放。上层稳健域恰为 $Q^+\cup(R\times\{0\})$，上层稳定核恰为 $q^{-1}M$。两类分量都逐一投到 $M$ 的分量并保持实际输出集。
- $Q^+$、上层稳健域和上层稳定核分别由投影给出到 $M$ 的半代数同伦等价。这三条同伦不要求输出值固定。它们和整个高度空间缩向零截面的结论分开证明。
- 对每个非空紧测试集及正菜单大小，两种表示代价均由这个投影取到最小值。最小值是原始稳定分量代价，适用对象包括奇异的连续半代数满射。换任意实范数后的等式由 [all_norms](../StructureCompetition/Intrinsic/AllNorms.lean) 给出。

对于任意闭半代数目标 $L$ 和给定的半代数开限制 $M$，同文件的 `proper_realization` 证明正高度部分的相应结论。此处“开限制”只要求 $f|_M$ 作为到 $L$ 的映射是开的，$M$ 本身可以既不开也不局部闭。

[任意闭目标的加强结论](../StructureCompetition/Triangulation/FixedTarget.lean) 进一步构造相对最大开放限制，证明其半代数性以及相应的三种同伦等价。两类目标的区别见[第七章索引](CHAPTER7.zh.md)。

## 消除兼容剖分假设

[Induction](../StructureCompetition/Triangulation/Induction.lean) 的 `canMark` 对空间维数归纳，处理任意有限族有界半代数子集。零维使用一个顶点。后继步采用下列构造。

1. [公共投影轴](PROJECTION_AXIS.zh.md) 确保非零多项式沿竖线次数固定且首项系数恒定。有限族连续半代数截面覆盖所有实根，允许额外截面和重合。按点排序并加入上下界。底面上的有限组测试同时决定墙的重合、各墙及开段内的集合归属。
2. [底面限制](../StructureCompetition/ProjectionAxis/BaseFlags.lean) 把低维归纳结论限制到紧底面。每个点的最大标记决定测试结果。两墙在该点相等，当且仅当它们在其支撑的每个顶点均相等。一个方向用面内极限，反向用最大标记。
3. [棱柱](../StructureCompetition/Triangulation/Prism.lean) 以底面顶点和对应的高度值组成新顶点。一个单形选择两道相邻墙和一个枢轴，枢轴前后分别置于上墙与下墙，枢轴允许分配在两墙上。顶点处相同高度合并，零权重和退化间距均允许。[覆盖](PRISM_COVER.zh.md) 利用前缀权和选枢轴。[唯一性](../StructureCompetition/Triangulation/VerticalUnique.lean) 分开处理不同墙段、同段不同枢轴以及同枢轴。前两种用逐顶点的分离高度，后一种用剩余一阶矩。
4. [线性高度比较](../StructureCompetition/Triangulation/WallTests.lean) 只依赖支撑。各墙重合关系已由底面保证，因而[伸缩](../StructureCompetition/ProjectionBands/Stretch.lean) 将线性区间逐段送回实际区间。即使两端合并，所得映射也连续、半代数且一一对应。[支撑判定](../StructureCompetition/Triangulation/SupportTests.lean) 把所有集合的归属传回新复形。再做重心细分，将支撑判定改成最大顶点判定。
5. [有界化与标记](PROPER_MARKED.zh.md) 将一般参数空间连同两个标记集合一起处理。[局部提升](PROPER_LIFTING.zh.md) 使用统一指数而允许阈值依赖参数。最终语句不要求外加剖分、局部提升或同伦见证。

## 核验边界

[独立数学审读](TRIANGULATION_REFEREE.zh.md) 与 [稳定核审读](INTRINSIC_CORE_REFEREE.zh.md) 分别记录审查范围。早期作者记录中的待补假设按当时的批次理解。全章验收以[主工程实测](../../../Monograph/FORMALIZATION_STATUS.md)和逐模块清单为准。关于稠密可达、有限分量与逐步降维的证明见[半代数几何](SEMI_GEOMETRY.zh.md)，这些定理使用直接构造，无需另假设 Hardt 平凡化。
