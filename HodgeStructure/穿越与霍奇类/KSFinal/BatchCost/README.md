# 重复请求的平均节省，恰好决定共同下界最小误差

在[二幂 Fermat 的四字生成模型](../Surface/GEOMETRY.md)中，记 $B(S)$ 为目标的最低付费输入数。任给非空请求族 $S_i$，不要求索引集有限。各请求均可生成，期望给出的下界 $b_i$ 有统一上界。取全局实可加下界 $p$，即在每个生成费用为 $m$ 的字上读数至多 $m$。则最小统一余量恰为

$$
\min_p \sup_i (b_i-p(S_i))
    =\sup_{I\ne\varnothing}
        \frac{\sum_{i\in I}b_i-B\!\left(\sum_{i\in I} S_i\right)}{|I|}.
$$

右端取所有非空有限多重集。左端能取到，Lean 用可行余量集合的最小元素表述，避免对不受上界约束的价格取实数上确界。右端用所有实际生成方案代替最优方案，值相同。取 $b_i=B(S_i)$ 即得到实际平均节省的上确界。即使没有统一上界，单独一个给定的余量是否可行，仍等价于对所有允许重复的有限批次成立相应不等式。

## 为什么这里真的要允许重复

只要有一个内部位置，取该位置上方向相反的两个标准四字 $Q^+,Q^-$。给两个目标 $S_1=Q^+$，$S_2=2Q^-$。由[对偶公式](../Surface/README.md)，费用分别为一和二，合并 $n$ 份前者及 $m$ 份后者只需 $|n-2m|$。故平均节省是

$$
             \frac{2\min(n,2m)}{n+m}.
$$

若禁止任何请求重复，最大平均节省为一。允许重复时，在 $n=2m>0$ 达到 $4/3$。该位置读数取 $-1/3$，其他位置取零，恰使两个目标都差 $4/3$。单个目标的费用对正整数倍严格齐次，仍不足以免去共同误差问题中的重复。此例是公式的手算推论。

## Lean 入口

在 `KSFinal.BatchCost` 内，[whole](KSFinalBcSignal.lean) 用 `Surface.solve` 给出整个整数读数组的生成性。[realize_word](KSFinalBcSignal.lean) 证明在目标可生成时，按读数和按字计算的每项可行费用相同。于是[交换群的夹逼定理](../Additive)可真正用于这些非负多重集。[all_batches](KSFinalBcLinear.lean) 给出可行判据，[compare_loss、least_slack](KSFinalBcSavings.lean) 给出每个余量的判据和最小值。这个结论仍限于已指定的代表及生成规则。

## 回放

在本目录运行 `python -B verify.py`。可用 `--chord` 指定 [Chord](../../Chord) 目录，用 `--packages` 指定固定数学库依赖。Lean 4.37.1 单线程 `--trust=0`，警告视为错误。共 86 个本地模块，含本层三个证明模块及一个审计模块。核验 20 个声明，允许公理仅 `propext`、`Classical.choice`、`Quot.sound`。[只读观察器](PATHS.txt)核对 82 条证明路径，再以 `leanchecker --fresh KSFinalBatchCostCheck` 回放。见[核验记录](verified.txt)。
