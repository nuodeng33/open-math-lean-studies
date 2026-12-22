# 第一章原始入口与电路输出

固定研究提交 R 为 `084c682fdabdd61b3dacb44b6bfecb195a22f322`。本包核对 R 中 `MatrixFormal/MatrixFormal.lean` 第 4–33 行，并在原始实电路定义中补两个连接结论。声明前缀为 `MultiplicationBudget.Original32`。

## 30 个入口及 157 个上游模块

[Imports](Imports.lean) 依原序导入 30 项。递归所需的 157 个原模块由 [Legacy4371](../Legacy4371/README.zh.md) 的 120 项、[Extensions](../Extensions/README.zh.md) 的 4 项、[Generic32](../Generic32/README.zh.md) 的 23 项和 [Wires32](../Wires32/README.zh.md) 的 10 项构成。[历史表](ORIGINALS.tsv) 逐项给出新模块名、R 下相对 MatrixFormal 的旧路径及 Git blob。其他主题的入口和后续稿件不计入这 157 项。

[Audit](Audit.lean) 从实际导入环境取迁移后的模块名并与历史清单比对。[快照检查器](../verify_snapshot.py) 从 R 的原始入口独立遍历 `MatrixCertificates` 依赖，与历史表及各包存档对照。原始图中有些间接边在新版变为直接导入，详见[数学复核](../Audit/ORIGINAL32_REFEREE.zh.md)。

## 两个连接

- **01-OR-T** 对应 R 的 Product24TwinBridge、Product24TwinNeighborhood、MultiplicationRank32Membership。[actual_twins](Twin.lean) 在共同中心的完整 33 维实邻域内，对每个系数向量给出恰为 32 次的实多项式和六门程序，其第五门有不同实因子。把同一目标扩到复数域，又得到一组有序的非实共轭因子，四对系数逐项共轭。后一组不能当作第二个实程序，也不能推出有序复次数的奇偶性。
- **01-OR-R** 对应 R 的 Degree32FiveCoefficients。[actualB_image](Rows.lean) 证明首一、31 次项为零、恰为 32 次的实际 B 输出在第 23、24、15、16、7 行投影为整个实五维空间。收缩族闭包的判别式非负，点 `(6,1,0,0,-4)` 取值为 −12。`contracted_miss_realizable` 给出与该闭包不交而整块均可由实际 B 投影实现的非空开集。`test_rows_iff` 只约束依赖这五行的判据，完整目标仍可能受到其他行约束。

## 复现

沿用已通过 [Legacy4371](../Legacy4371/README.zh.md) 严格构建的固定核心。令 `CORE` 指向该构建目录，在仓库根执行以下命令。

```sh
python3 -IB Monograph/Original32/check.py --core-build "$CORE"
python3 -IB Monograph/verify_snapshot.py
```

第一条重新编译并逐项重放核心之外的 37 个上游模块以及本包 4 个模块。以 Lean 4.37.1、`--trust=0` 检查全部 [47 个本地常量](AUDIT.json)，其中 [10 个具名证明](DECLARATIONS.tsv)。公理只用三标准公理的子集。第二条对照提交的 Git 对象及固定历史版本，不运行 Lean。

[独立重建](../Audit/ORIGINAL32_BLIND.zh.md) 另从研究稿复算两个完整采样矩阵的秩，以外部 Lean 文件检查三项应用，并逐字节复核三个快照。
