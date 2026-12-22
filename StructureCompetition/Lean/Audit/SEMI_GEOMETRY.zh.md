# 第七章 · 半代数模型的分量和稳健输出

固定 [INTRINSIC §2](https://github.com/nuodeng33/open-math-lean-studies/blob/084c682fdabdd61b3dacb44b6bfecb195a22f322/StructureCompetition/INTRINSIC.md)、[STABLE-CORE §1](https://github.com/nuodeng33/open-math-lean-studies/blob/084c682fdabdd61b3dacb44b6bfecb195a22f322/StructureCompetition/STABLE-CORE.md)。命名空间 `StructureCompetition.SemiGeometry`。多项式、半代数性和量词消去采用[实投影](REAL_PROJECTION.zh.md)的内在定义。

## 第一批 · 最后一个实坐标

[Strips](../StructureCompetition/SemiGeometry/Strips.lean) 的 `strips` 将任意有限维实赋范空间 E 与实直线的积中的半代数子集覆盖为有限多个部分。每一部分仍半代数，沿第二坐标的截面为序凸集，允许空、单点或无界区间。投影到第一坐标相对于自己的像开放。`OpenFibers` 的逐点含义是给定原纤维中一点及其邻域，对于附近所有仍有点的纤维，该邻域都含有新点。

把原条件中的多项式按最后一个变量拆出，补齐所有导数，按完整符号表分类。[Moving](../StructureCompetition/SemiGeometry/Moving.lean) 逐个添加最高次数的多项式。非零值由连续性处理。遇到零值且导数也为零时，中值定理使多项式在旧截面上为常数。简单零点则用两侧固定测试值以及旧截面上的导数符号，将新根限制在所需邻域内。这个证明不假设专门化后的次数固定。

第二十轮包含 Parameters、Trapping、Crossing、Moving、Cover、Strips 共 6 源，23 条具名证明。按文件名升序的 SHA-256 清单摘要为 `4ace1ddc651588dfe2260d92ad8b7d3e29ebc20e63ebfe6975cc659a04ea3917`。上层选择、路径、一般投影和矩阵应用分批列入。
