# Kuga–Satake 末端的线性代数

本目录核验 Clifford 代数、Spin 作用、交替张量和迹分解。它与几何手证明的边界见 [REVIEW.md](REVIEW.md)。没有把几何结论作为 Lean 公理。没有把这组线性代数结论等同于霍奇猜想的形式证明。

## 先读哪几个声明

| 文件与声明 | 可核验的结论 |
| --- | --- |
| [KSFinalThirtyTwo](KSFinalThirtyTwo.lean) 的 `Family.thirty_two` | 8 个两两反交换、平方为非零标量的 32 阶矩阵，给出同一对四元迹对偶基，对一切输入矩阵精确重建。 |
| [KSFinalCentralizer](KSFinalCentralizer.lean) 的 `Family.centralExpansion` | 任意含偶数个上述生成元的结合代数，分解成全部 Clifford 单项式乘同一交换子代数的直和。 |
| [KSFinalBands](KSFinalBands.lean) 的 `signs_span`、`signs_independent` | 一族有限、两两交换的对合可按符号联合分解。 |
| [KSFinalFormula](KSFinalFormula.lean) 的 `observe_formula` | 交替乘积含阶乘归一化，并按奇偶性修正右端。 |
| [KSFinalRetraction](KSFinalRetraction.lean) 的 `split_observe` | 所有外幂都有显式 Spin 等变左逆，适用于任意非退化、维数至少二的二次空间和任意非各向同性修正向量。 |
| [KSFinalEncode](KSFinalEncode.lean) 的 `Frame.split_end` | 从正则偶 Clifford 模的全端同态等变嵌入若干份外代数，给出显式等变收缩。 |
| [KSFinalTransfer](KSFinalTransfer.lean) 的 `Frame.recover`、`Frame.fixed_tensor_iff`、`Frame.transfer` | 在任意张量次数下，按每个位置的外幂次数分块并逐块传递同时不变量。最后一个声明以返回像属于指定子空间为假设。 |
| [KSFinalPeriod](KSFinalPeriod.lean) 的 `similarity_injective`、`period_sq`、`intertwine_period` | 非零比例相似嵌入诱导偶代数单射，与归一化周期左乘相容。 |

`Family` 线和 `Frame` 线分别针对矩阵模型、正则模。二者各有独立的适用范围。通用引理处理基域特征不等于二的情形，张量幂归一化另用特征零。没有把 `spinGroup Q` 的基域点自动等同于霍奇群或其复化。证明中集合 `H` 可任取。

## 重放

Lean 4.37.1，依赖与本仓同版。准备已构建的 Lake packages，具体版本见 [verify.py](verify.py)。在本目录执行

```sh
python verify.py --packages ../Lean/.lake/packages
```

脚本核对 9 份依赖的 Git 提交及本地同名模块冲突。在临时空目录用 `--trust=0 -j1 -DwarningAsError=true` 按序重编 29 个本地模块。核对 [KSFinalCheck](KSFinalCheck.lean) 列出的 226 个公开声明，仅许可 `propext`、`Classical.choice`、`Quot.sound`。在单独进程运行 [PATHS.txt](PATHS.txt) 检查 78 对证明项依赖，再用 `leanchecker` 重放本地模块和 `--fresh KSFinalCheck` 的传递依赖。检查器单独编译，不进入定理导入链。本地运行记录见 [verified.txt](verified.txt)。
