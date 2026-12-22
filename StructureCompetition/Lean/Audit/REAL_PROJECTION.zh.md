# 第七、十章 · 实多项式符号与投影

对应 [INTRINSIC §2](https://github.com/nuodeng33/open-math-lean-studies/blob/084c682fdabdd61b3dacb44b6bfecb195a22f322/StructureCompetition/INTRINSIC.md) 与 [MOMENT-COMPARISON §6](https://github.com/nuodeng33/open-math-lean-studies/blob/084c682fdabdd61b3dacb44b6bfecb195a22f322/StructureCompetition/MOMENT-COMPARISON.md) 共同用到的实投影定理。命名空间 `StructureCompetition.RealProjection`。

## 所证定理

在实向量空间上，由常数和实线性泛函经过加法和乘法生成的标量函数构成 `PolyRing`。`Semi` 要求谓词的真假由有限组多项式的正、负、零符号完全决定。[Coordinates](../StructureCompetition/RealProjection/Coordinates.lean) 的 `coordinate_iff` 和 `finite_table` 将这一定义与有限维空间的多元多项式、有限个允许的符号表双向对照。

[Quantifiers](../StructureCompetition/RealProjection/Quantifiers.lean) 的 `Semi.exists_vector`、`Semi.forall_vector` 允许对任意有限维实向量空间量化，`Semi.project_fst` 给投影定理。量词无需限制在有界集内，可与布尔运算、有限合取析取、多项式映射拉回组合。[Maps](../StructureCompetition/RealProjection/Maps.lean) 处理双线性求值和加权和。

## 证明路线

1. 取交换环上的有限族一元多项式，系数由同态映入实数。[Interval](../StructureCompetition/RealProjection/Interval.lean) 与 [Cells](../StructureCompetition/RealProjection/Cells.lean) 把中值定理用于所有导数。完整符号相同的端点之间仍保持符号，弱端点允许部分条件变成零。
2. 加入一个多项式时，先在有界截段求所需符号的见证。有限边界来自其他条件的零点、临界点或截段端点。无穷远两端用首项符号比较。中间值定理与弱端点逼近处理零值及严格符号。[Transfer](../StructureCompetition/RealProjection/Transfer.lean) 汇合这些分支。
3. [Reduction](../StructureCompetition/RealProjection/Reduction.lean)、[Specialize](../StructureCompetition/RealProjection/Specialize.lean) 与 [Guards](../StructureCompetition/RealProjection/Guards.lean) 处理最高项消失、整式消失及降次。保留伪除乘子的非零性与符号，才能从较低次的余式恢复原符号。
4. [Projection](../StructureCompetition/RealProjection/Projection.lean) 的 `project` 按最大次数及该次数的项数归纳，得到有限个系数环符号测试。测试相同的两个实值同态可相互传递任意一元符号见证。[Eliminate](../StructureCompetition/RealProjection/Eliminate.lean) 将末个实坐标独立出来，随后对有限生成集归纳。

## 验证边界

第十九轮覆盖 17 个源、126 条具名证明。按文件名升序对 `sha256sum *.lean` 的清单再取 SHA-256 得 `99cbcc92d699324c6e4fab06f04c4e94c3b9b46d7e8d489d692886fb55860372`。[第三关](REAL_PROJECTION_REFEREE.zh.md)与[独立重建](REAL_PROJECTION_BLIND.zh.md)的冻结范围至 Quantifiers 共 16 个源、121 条具名证明。Coordinates 的五条在此另计。实投影本身未给幂次增长、分量有限性或 Hardt 平凡化。
