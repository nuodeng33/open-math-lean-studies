# 01-CX · 同为 32 次的复系数逼近

固定研究提交 `084c682fdabdd61b3dacb44b6bfecb195a22f322` 的 [34 参数图及复数论断](../../MultiplicationBudget/README.md#L176) 和 [三张实际参数图](../../MultiplicationBudget/degree32/classification.md#L49-L61)。命名空间为 `MultiplicationBudget.ComplexChart`。这里标量、参数及输出均可为复数。

## 对实际程序的结论

[Common.lean](Common.lean) 中的 `same_degree_with_fixed_slot` 取任意满足 `p.natDegree = 32` 的复系数多项式及任意正误差。原稿 34 个权重的零基第 29 项固定为 5。存在其余权重，使得从 1 和 X 开始的六乘程序输出 q，满足

- q 的次数恰为 32。
- 0 到 32 次的每个系数误差都严格小于给定正误差。
- 三个 35 权重族 `square16`、`product20`、`product24` 均有参数精确产生 q。参数允许依赖于族。

更强的 `common_principal` 给出四个实际像共同包含一个非空 Zariski 主开集，`common_dense` 给出复欧氏稠密性。该证明没有要求输入 p 落在主开集内，也未推出每个 p 都能精确表示。实数参数仅提供实开像，实同次稠密性和 d(6) 仍然开放。

## 证明路线

1. [Principal.lean](Principal.lean) 在素谱上用有限表示的 Chevalley 定理。代入单射保证源的零素理想映到目标的零素理想。由可构造性取出一个主开集。对代数闭域，用极大理想和零点定理将主开集内的点提升为实际参数。`pointwise_constructible` 另给出实际点像的可构造性。
2. [Dominance.lean](Dominance.lean) 用实开球内的无限直积证明复系数多项式代入单射。把最高次坐标乘入主开集的定义多项式。再次用直积唯一性证明其非零集稠密。
3. [Circuit.lean](Circuit.lean) 与 [Specialize.lean](Specialize.lean) 证明逐门实际计算、次数上界及系数代入相容。因次数至多 32，取 33 个槽保留全部系数。
4. [Weights.lean](Weights.lean) 从 [Extensions](../Extensions/README.zh.md) 的实邻域和固定核心的三图开像得到四个主开集。[Common.lean](Common.lean) 用非零多项式之积取交，实例化到任意 32 次目标。[01-J34-N](../Chart34Exact/README.zh.md) 是同一实图的数值复核，此处只需其实开像。

## 重现

从仓库根目录执行。环境变量 `CORE_BUILD` 指向 [固定核心复算](../Legacy4371/README.zh.md) 保留的已核验构建目录。使用同一 Lean 4.37.1 和 Mathlib 固定版本。

~~~sh
work=$(mktemp -d)
python3 -B Monograph/ComplexChart/check.py --core-build "$CORE_BUILD" \
  --build-dir "$work/proofs" --report "$work/complex-chart.json"
~~~

[检查器](check.py) 先对固定核心、上游四个实际依赖和检查器本身验证源码摘要，再从空目录编译和重放这四个依赖及本包七个模块。全程 `--trust=0`，逐项核对 [124 个本地常量](AUDIT.json) 的公理与 [39 条具名证明](DECLARATIONS.tsv)。允许的并集为 `propext`、`Classical.choice`、`Quot.sound`。默认逐字节核对两张表。[独立语义审查](../Audit/COMPLEX_CHART_REFEREE.zh.md) 记录了复点提升、实开球、最高槽及程序预算的核对。
