# 椭圆分解与两张三行表的 Lean 核验范围

## 一　森林的模型数下界

[EllipticForest](./EllipticForest.lean) 的输入为实线性空间上的复对称矩阵族。每行在全空间上单射，不同行在每次共同取值时 Hermite 正交。对一张给定的允许图和一个子模，只要求其支撑在图中，以及有两个不同邻点时，它们不能另有共同的非零列。这是[第 112 份](./112-elliptic-cost.md)由森林给出的假设。Lean 取任意两枚实向量的和作极化，证明行上的唯一可能邻点对整份子模都固定。

[EllipticLine](./EllipticLine.lean) 以整行删去对角元的核是否为零作两种情形。核维数至多二。若核中有非零向量，极化后的标量等式把每个邻点上的允许值压到一条实线以内。这一步以共轭、乘法、复数域实维数和复单位的非实性直接核验。[EllipticSpan](./EllipticSpan.lean) 使用维数公式，证明同一分解上的一份模型贡献至多三维，两份或以上合计至多两倍模型数。

[EllipticBatch](./EllipticBatch.lean) 允许每一批重新选择自己的整份矩阵族，不要求它与上一批实际上互相酉合同。因此下界的适用范围还略广。每张图仍用 512 个顶点。[EllipticBudget](./EllipticBudget.lean) 中，给定十九维全空间已张满，`KSElliptic.floor` 推出 $t\ge\max(7,\lceil(20-q)/2\rceil)$，`KSElliptic.forced` 推出至多六套分解用七份模型时实际有六套，且恰有五套各用一次，五份都必须实际给三维。`modelCount` 与 `table` 检查上界分组的数量算术。上界中有理酉合同、几何粘接和实际微分仍为手证。

## 二　六槽系数的独立内核计算

[EllipticTetrahedron](./EllipticTetrahedron.lean) 定义三行关联表、六枚有序基二元组、三阶行列式和外积逆序号。以列表枚举所有置换，对[第 119 份](./119-tetrahedron.md)的直接交替系数求和，内核给出总值 $-360$ 与转移数 $23040$。

[EllipticTwoKernels](./EllipticTwoKernels.lean) 使用[第 121 份](./121-two-kernels.md)的三行表。固定最前两枚槽的标签，分成三十六块。每一块中由内核直接计算剩余四枚标签的全部赋值。定理 `KSElliptic.TwoKernels.exact` 对任意给定的六枚合法标签证明，两项之差在出现重复时为零，在无重复时为相应逆序号。总计 $46656$ 份，既包括全部非零项，也包括所有应为零的项。用了 `decide +kernel`，没有把 Python 返回值或预筛列表送入定理。

## 三　复查方式

```text
python elliptic-replay.py --packages /path/to/.lake/packages
python two-replay.py --packages /path/to/.lake/packages
```

两个脚本以固定依赖版本，在各自的空目录由源码重编本地模块。均用 Lean 4.37.1、单线程、`--trust=0` 与警告作错。声明清单和独立观察器还原证明项之间实际经过的路径。[第一组](./ELLIPTIC-PASS.txt)为七个模块，二十一条定理，十八条路径。[第二组](./TWO-PASS.txt)为三个模块，三十八条定理，三十七条路径。两组共用同一份 `EllipticTetrahedron` 源码。两组的指定声明均至多涉及标准三项公理，逐模块回放及各自的 `leanchecker --fresh` 均通过。

已形式化的范围是第一节列出的线性代数与计数和第二节的两张有限系数表。由曲线产生森林、从两次几何拉回得到带号子式、Shioda–Inose 转移、交叠下降及第 126–127 份的正交不变量环等均仍为手证。
