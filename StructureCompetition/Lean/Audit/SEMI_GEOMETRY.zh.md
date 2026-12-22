# 第七章 · 半代数模型的分量和稳健输出

固定 [INTRINSIC §2](https://github.com/nuodeng33/open-math-lean-studies/blob/084c682fdabdd61b3dacb44b6bfecb195a22f322/StructureCompetition/INTRINSIC.md)、[STABLE-CORE §1](https://github.com/nuodeng33/open-math-lean-studies/blob/084c682fdabdd61b3dacb44b6bfecb195a22f322/StructureCompetition/STABLE-CORE.md)。命名空间 `StructureCompetition.SemiGeometry`。多项式、半代数性和量词消去采用[实投影](REAL_PROJECTION.zh.md)的内在定义。

## 第一批 · 最后一个实坐标

[Strips](../StructureCompetition/SemiGeometry/Strips.lean) 的 `strips` 将任意有限维实赋范空间 E 与实直线的积中的半代数子集覆盖为有限多个部分。每一部分仍半代数，沿第二坐标的截面为序凸集，允许空、单点或无界区间。投影到第一坐标相对于自己的像开放。`OpenFibers` 的逐点含义是给定原纤维中一点及其邻域，对于附近所有仍有点的纤维，该邻域都含有新点。

把原条件中的多项式按最后一个变量拆出，补齐所有导数，按完整符号表分类。[Moving](../StructureCompetition/SemiGeometry/Moving.lean) 逐个添加最高次数的多项式。非零值由连续性处理。遇到零值且导数也为零时，中值定理使多项式在旧截面上为常数。简单零点则用两侧固定测试值以及旧截面上的导数符号，将新根限制在所需邻域内。这个证明不假设专门化后的次数固定。

第二十轮包含 Parameters、Trapping、Crossing、Moving、Cover、Strips 共 6 源，23 条具名证明。按文件名升序的 SHA-256 清单摘要为 `4ace1ddc651588dfe2260d92ad8b7d3e29ebc20e63ebfe6975cc659a04ea3917`。上层选择、路径、一般投影和矩阵应用分批列入。

## 第二批 · 分量、密度与极大策略

[VectorSections](../StructureCompetition/SemiGeometry/VectorSections.lean) 在有限个半代数基底上给出连续选择。先在非负的非空截面上取下确界 $a$，将截面在 $a+1$ 处截断，取截断后的上确界 $b$。序凸性使得 $(a+b)/2$ 属于原截面，单点情形单独检查。由量词消去得到选点的半代数图。把单值图再分成投影开放的部分，每部分上的选点连续。反射处理负半轴，复合处理向量值。

[PathCover](../StructureCompetition/SemiGeometry/PathCover.lean) 对实维数归纳。在每个选点连续且基底路径连通的部分，沿截面连接到所选截面，再沿基底路径移动。[Curve](../StructureCompetition/SemiGeometry/Curve.lean) 对闭包点 x 取距离小于正参数 t 的集合，在足够小的穿孔区间上连续选点，补上 t 为零的端点。由有限路径连通覆盖得到每个半代数子集的局部路径连通及分量有限性。辅助邻域采用有限个坐标差，原空间可带任意实范数。

[OpenCover](../StructureCompetition/SemiGeometry/OpenCover.lean) 对投影的纤维维数归纳。给定非空相对开集，依次缩小它，使每一部分在基底上的像在小开集内要么全部出现，要么不出现。这来自有限组连续多项式符号，对相对拓扑同样成立。[Generic](../StructureCompetition/SemiGeometry/Generic.lean) 据此证明每个实际原像点的邻域都能提升附近目标。对输出图应用这一结论，[Dense](../StructureCompetition/SemiGeometry/Dense.lean) 得稳健输出稠密。该论证不使用 Hardt 平凡化作为前提。

[Loci](../StructureCompetition/SemiGeometry/Loci.lean) 核对任意参数空间 P 在实向量空间 E 的拓扑嵌入 e 和连续输出 f。只要求集合 $\{(f(p),e(p)):p∈P\}$ 半代数。以相对邻域检验原有 `openLocus` 和 `robustLocus`，不改变原始量词。[Maximal](../StructureCompetition/SemiGeometry/Maximal.lean) 的 `attainability` 与 `maximal_strategies` 将局部路径连通、分量有限、稳健像稠密直接接回 `StructureCompetition.Components`。任意非空策略族均可比较，包括无限多个成员，各成员可取对应分量闭包中的任意非空子集。稠密时自适应极限不变，逐菜单比较误差差值。这里的菜单数为任意正整数。

共 28 源，[第三关](SEMI_GEOMETRY_REFEREE.zh.md)与[独立重建](SEMI_GEOMETRY_BLIND.zh.md)完整核对该定理。

## 第三批 · 稳定步数与同时最小值

[Dimension](../StructureCompetition/SemiGeometry/Dimension.lean) 用线性投影能取到的最大开像维数定义非空实半代数集的维数。目标是 $\mathbb R^k$，要求投影像的内部非空。取闭包保持此维数。若子集和母集维数相同，从达到该维数的子集投影中选出连续局部截面。将母集的投影逐个增加一个原坐标，所得像都无内部。按一维截面再分块后，可在更小的非空开集内把该截面与其他取值一致分离。逐个坐标取公共开集和正间距，证明截面在母集中含一个相对邻域。[Drop](../StructureCompetition/SemiGeometry/Drop.lean) 得出非空、无相对内部的半代数子集必严格降维。

[Iterates](../StructureCompetition/SemiGeometry/Iterates.lean) 保持原底集 $L=\overline{f(P)}$。各轮的保留集以及 $B_i=f(P_i\setminus P_{i+1})$ 半代数。[Failure](../StructureCompetition/SemiGeometry/Failure.lean) 对 L 和各个 $\overline{B_i}$ 分别应用相对开放性。沿坏值闭包的提升与原工程中闭包外的提升合并，得到 $B_0$ 在 L 内无相对内部，$B_{i+1}$ 在 $\overline{B_i}$ 内无相对内部。空坏值集单独由原有永久性引理处理。[Stabilization](../StructureCompetition/SemiGeometry/Stabilization.lean) 推出 $d=\dim L$ 时 $P_d=P_{d+1}=M$。M 的分量只对 M 的相对拓扑断言开放。

[Presentations](../StructureCompetition/SemiGeometry/Presentations.lean) 的 `Presents` 要求连续满射，且参数空间存在到某一有限维坐标空间的拓扑嵌入，使映射图半代数。空间和嵌入可随表示变化。[Realization](../StructureCompetition/SemiGeometry/Realization.lean) 将原工程的 $P×\{0\}\cup M×(0,1]$ 证为这种表示，把复合映射图、非空分量和自适应极限接回原定义。[Minima](../StructureCompetition/SemiGeometry/Minima.lean) 的 `simultaneous_minimum` 以集合最小值给出两种规则的同时最优及同一实现，覆盖所有正整数菜单数、非空紧测试集和任意输出范数。投影有连通纤维和连续截面。`strict_iff` 对每个表示都用其实际的自适应极限。此处未要求实现映射适当，PROPER-CORE 的相应加强另计。

至 Minima 的 43 个源文件中，171 条具名证明经逐项公理检查。按文件名升序的摘要为 `6b3b2073c22b67a7f9f1f83bcef473cf048a2dc28833c124f5b6c1c98b004cc3`。[稳定核复核](SEMI_STABLE_REFEREE.zh.md)包含 Coordinates 移植补审，[独立复现](SEMI_GEOMETRY_MINIMA_BLIND.zh.md)核对 69 个依赖闭包模块及外部检验。
