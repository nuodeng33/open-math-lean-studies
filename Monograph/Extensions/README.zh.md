# 原始电路、普通射线与不稠密性查询

研究快照 `084c682fdabdd61b3dacb44b6bfecb195a22f322`。4 份迁移原件分别为 MatrixFormal/MatrixCertificates 中的 MultiplicationRank、MultiplicationOpen、MultiplicationMonomialRays 和 MultiplicationUniversalQuery。原始 Git 对象编号逐项记入 [AUDIT.json](AUDIT.json)，旧树保持原版本。新证明为 Chart34、Neighborhood 和 BudgetQuery。以下声明均以 `MultiplicationBudget.` 开头。

## 01-J34 · 较早的实开像证书

原件 [MultiplicationChart](../../MatrixFormal/MatrixCertificates/MultiplicationChart.lean) 使用 34 个权重，固定第 29 列，33 个自由方向在 0 至 32 处采样。与三族分类里使用的 35 个权重和另一组采样中心分开核验。

- [MultiplicationRank](MultiplicationRank.lean) 保留原整数表，核对每一项真实导线导数及逆矩阵乘积。[MultiplicationOpen](MultiplicationOpen.lean) 的 `Chart.jacobian_det_ne_zero` 和 `Chart.sample_image_interior` 给出采样映射局部开像。
- [Chart34](Chart34.lean) 的 `Chart.embedded_circuit` 把第二门右因子中的一次权重设零，交换第四至六门左右因子的顺序，得到完全相同的 product20 电路。`Chart.poly34_computed` 给出六门计算和次数上界。`Chart.sample34_eval`、`Chart.grid34` 接到有序系数。
- [Neighborhood](Neighborhood.lean) 的 `Chart.coefficients34_interior` 和 `Chart.neighbourhood34` 通过可逆采样矩阵将邻域转回 33 个实单项式系数，每个邻点都由原始六门实现。

## 01-RAY · 过单项式的直线

对应 [MultiplicationBudget/README.md 的 Straight lines through the monomial](../../MultiplicationBudget/README.md#straight-lines-through-the-monomial) 和 [迁移证明](MultiplicationMonomialRays.lean)。

`MonomialRays.exact_ray` 对任意次数至多 32 且三次系数非零的实方向 q，证明所有充分小的非零实数 t 均使 $X^{32}+tq$ 次数恰为 32 且可用六次乘法精确计算。正负方向均包含，允许最高次系数变化。若 q 恰为 31 次，`exact_ray_near_and_far` 还覆盖同一直线两侧充分远的点。用 29 次实根归一化以后低三项可以很大，`wire_add_low` 用真实电路的第 27、28、29 个零基权重恢复它们。

`MonomialRays.no_omitted_open_cone` 和 `MonomialRays.tangentConeAt_monomial` 都在全部 33 个系数中成立。后者在当前 Mathlib 中使用趋于零的真实位移列和缩放后趋于指定方向的向量列。半径依赖方向，不能得到统一球，也不排除逐渐变窄的开缺口。

## 01-Q 与 05-Q · 实系数查询

[原生成器](../../MultiplicationBudget/degree32/global_query.py) 的 Git blob 为 `e3407d013910548ad39899b6277f73ae266d2f06`。每次乘法的两个因子都有独立实权重，前序寄存器按时间排序，标量项自由。每步用卷积传播，约束只施加于最终输出。

- [MultiplicationUniversalQuery](MultiplicationUniversalQuery.lean) 的 `UniversalQuery.computes_iff_output`、`run_coeff` 和 `holeSentence_iff_dSix_eq_thirty`，在六门下保留至 64 次的 65 个输出槽，量化缺失的开盒。
- [BudgetQuery](BudgetQuery.lean) 的 `UniversalQuery.program_iff` 和 `slots_image` 对任意自然数预算 m、次数 r 给出实际程序与系数约束的双向对应。只要需要，就在程序前补零乘法。若 $r>2^m$ 则约束不可能满足。$r=0$ 时也要求目标常数非零。
- `UniversalQuery.box_iff` 把指定正半径盒的缺失等同于同次输出距中心均至少该半径。`freeBox_iff`、`rationalBox_iff` 说明非稠密等价于存在实开盒，也等价于存在有理中心、正有理半径的开盒。`six_query` 恢复六门 32 次版本。

这里只证明了数学查询与电路、闭包的关系。生成器的命令行把预算限制在 0 至 9，文本解析和外部求解器均不在受信证明中。没有判定待解命题。

## 复算

```sh
cd Monograph/Legacy4371
lake exe cache get
python3 -B verify.py --build-dir .lake/clean-core
python3 -B ../Extensions/check.py --core-build .lake/clean-core
```

已有经完整核验且固定源码指纹一致的核心可直接使用最后一行。也可省略 `--core-build`，由脚本另建并验证核心。8 个模块已严格编译和逐模块重放，460 个常量通过公理双查，见 [114 条具名证明](DECLARATIONS.tsv)。所有公理均属标准三项子集。独立复审另记。
