# 实二次乘法秩六的混合支撑

**结果。** 对 $E=\mathbb Q(\sqrt d)$，其中 $d>1$ 平方自由，且为两有理平方和，取 $D=(-1,\sqrt d)_E$。取纯四元数上约化范数负半迹给出的秩六 K3 型族。对于满单点群、两两独立的任意多个参数，曲面、伴随的阿贝尔四维簇与 Kuga–Satake 阿贝尔簇的任意混合幂满足有理广义霍奇猜想。允许在幂中任意重复同一参数。几何结论为手证，依赖下列两条路径中至少一条。

[现有混合支撑方法](https://hexagonmath.org/pdf/2612.04019v1#page=29)指出该类型缺少只由紧因子作用的一次分量。这里直接采用一个参数的分裂方向搭配另一个参数的紧方向。对 $r$ 个独立参数，若要用阿贝尔簇的最低次数来源供应全部目标，保留原有各阿贝尔四维簇后，所需额外维数恰为 $8\binom r2$。不把这个最小性加在任意代数子簇上。

1. [模型、参数和等源分解](./01-model.md)。两参数把同一八维二次型分为四个角。每对提供一簇维数八的新等源因子。
2. [两地点重排](./02-switch.md)。第一条路径从[第 615 份第一节](../../615-八维二次空间的两类半旋量在代数对应中相遇.md)的指定代数类取得四角重排。第二条独立路径采用[九月的指定 K3 对应定理](https://raw.githubusercontent.com/openai/math/main/preprints/Algebraic-Kuga-Satake-correspondences-and-Hodge-conjectures-on-a-K3-quadratic-locus-September-30-2026/build/paper.tex)及 [Floccari 的结果](https://arxiv.org/pdf/2501.02315#page=26)。两路均不调用一般 CM 霍奇猜想。
3. [实际支撑](./03-support.md)。在全部重数空间上同时完成配平、下降与支撑。加入实际 K3 曲面另用 Floccari 的代数分裂。
4. [费用和最小维数](./04-budget.md)。在给定重排操作中每个交叉预算均有匹配上界与下界。另在允许任意阿贝尔簇和任意 Hodge 态射时证明所有成对因子的必要性。

## 核验边界

* [基本模型](./KSFinalRmTrace.lean) 和[双平方参数族](./KSFinalRmParam.lean)检验有理坐标的二次式、等距和逆。
* [四位置张量](./KSFinalRmSwitch.lean) 与[两次重排](./KSFinalRmLift.lean)用二元标准模上的真实交替配对，逐项还原交换映射。缩并回任意两位置输入，给出实际左逆。
* [整数来源](./KSFinalRmBudget.lean)、[分开计算](./KSFinalRmLocal.lean)、[每次交换](./KSFinalRmCut.lean)及[最优费用](./KSFinalRmOptimal.lean)给任意有限指标集上的构造和最少次数。
* [最低次数的刚性](./KSFinalRmRigidity.lean)检查单个一次分量的两处宽度与位移约束所强制的最高权表。由 Hodge 圆推出这些约束、得出相应简单等源因子等仍是手证。

几何输入的代数性、Clifford 和 Hodge 结构的识别、实型、代数对应、支撑及下降不在本组 Lean 验证范围。一般有理霍奇猜想依然没有解决。

## 回放

在本目录运行 `python verify.py --packages /path/to/.lake/packages`。用脚本固定版本的依赖，Lean 4.37.1 以 `--trust=0 -j1 -DwarningAsError=true` 重新构建全部本组文件，核对[公理清单](./KSFinalRealPairsCheck.lean)与[证明路径](./PATHS.txt)，再执行 `leanchecker --fresh`。见[回放记录](./verified.txt)。
