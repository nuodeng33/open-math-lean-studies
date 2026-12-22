# 第一章三张系数雅可比子式

本包对应 01-J-M。研究版本 `084c682fdabdd61b3dacb44b6bfecb195a22f322` 的 [classification.md 第 3–13、53–61 行](../../MultiplicationBudget/degree32/classification.md#L3-L13)，参数和列的顺序见 [classify.py](../../MultiplicationBudget/degree32/classify.py)。Lean 命名空间为 `MultiplicationBudget.Rank32.Minors`。

[manuscript_minor](Result.lean) 证明每张图的 33 阶实系数雅可比行列式等于某个整数的实数像，而且这个整数模 101 的余数恰为表中最后一列。行按次数 0 至 32 升序。权重按 [模型](../Legacy4371/MatrixCertificates/MultiplicationRank32Model.lean) 的 `origin` 排列，保留第 0 至 28 和第 31 至 34 列。零偏移时最高次读出权重为 70。

|形状|第五、六门|采样行列式模 101|系数子式模 101|
|---|---|---:|---:|
|A · square16|4×12 与 16×16|35|48|
|B · product20|8×12 与 12×20|85|30|
|C · product24|12×12 与 8×24|83|59|

## 从电路到余数

1. [Integral](Integral.lean) 在整数多项式上给每个活动权重一个一阶变量。`tangent_degree` 对值与一阶项同时追踪所有乘法次数。`tangent_eval` 与 `grid_mul_intJac` 将整数系数矩阵 $J$ 及其采样矩阵 $VJ$ 同真实导线对应，$V_{ij}=i^j$，不截断任何高项。
2. [Derivative](Derivative.lean) 从采样函数的严格导数和可逆 Vandermonde 恢复实系数导数。`intJac_is_derivative` 给出矩阵相等，包含每个坐标及其顺序。
3. [Factor](Factor.lean) 的 `grid_determinant` 给出 $\det V=87$ 模 101。对 [A](Sample16.lean)、[B](Sample20.lean)、[C](Sample24.lean) 三张采样矩阵，交换首尾两行后检查三角分解的全部 33 行。两因子的三角条件由定义保证，`factor_det` 恢复一次换行的符号。采样矩阵的条目复用旧核已证的 `C16.ca_all`、`C20.ca_all`、`C24.ca_all`，没有把数组与导线之间的关系设为前提。
4. `intJac_mod` 证明两种行列式之间的乘法公式。由于 $36·87=1$ 模 101，乘 36 得到三张系数子式的余数。与[全 35 列的秩](../Legacy4371/Connections/FullJacobian.lean)及[实开像](../Legacy4371/MatrixCertificates/Degree32RankWitness.lean)相容。非零子式不推出同次稠密性。

## 复算

```sh
cd Monograph/Legacy4371
lake exe cache get
python3 -B verify.py --build-dir .lake/clean-core
python3 -B ../Minors/check.py --core-build .lake/clean-core
```

若已有经校验且与固定核心源码逐项一致的空目录重建结果，可直接提供其路径。省略 `--core-build` 则会重建核心。Linux 上设置 `MF25_REPLAY_LOCK` 为共用锁文件路径可错开并发重放。

[本轮记录](AUDIT.json) 含 8 个模块、782 个本地常量，逐项核对 `#print axioms` 和导入重放。详见 [122 条具名证明](DECLARATIONS.tsv)和[独立整数复算](../Audit/MINORS_REFEREE.zh.md)。只使用三项标准公理的子集。独立盲审另记。
