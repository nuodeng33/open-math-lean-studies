# 分歧覆盖和幂零中心共同决定的最小检验深度

[几何手证](../PolarBridge/LINE.md)给出两类实际输入。存在的标签经过某个不超过 $E$ 的分歧即可在所有阶出现。不可能出现的标签在所选直线上被局部方程 $u^H=0$ 截住。对单项检验取 $u=t^e$ 并截断至 $q$。只要选中的正整数 $e$ 能按整除覆盖 $1,\ldots,E$，且每项都满足 $q\ge eH$，就能原样恢复全部标签。全部标签取并集，允许各次选择不同中心。

## 已形式化的部分

本包从域 $K$ 上的实际截断环 $K[[t]]/(t^{q+1})$ 开始。没有把幂根判据、最小深度或整除覆盖最优性作为公理。

* [same_iff、monomial_zero](KSFinalRjBasic.lean) 和 [exact_order、root_iff](KSFinalRjOrder.lean) 证明首项尚可见时，$z^a=t^e$ 可解恰好等价于 $a\mid e$。
* [Cover、Vertical](KSFinalRjTower.lean) 逐级写出真实方程。[simultaneous_lower、simultaneous_attainment](KSFinalRjSharp.lean) 证明保留第一项而同时排除第二项，必须共同达到分歧下界 $D^h$ 和截断下界 $D^hD^{h+1}$，且这两个值都可以取到。
* [Test、seen_exact](KSFinalRjMenu.lean) 给出一般输入的接口和充分条件。[witness、witness_iff、transfer](KSFinalRjFamily.lean) 构造一个同时检查所有整除条件的输入。任何通过它的正分歧检验组都适用于其他满足接口的输入。
* [top_forced、standard_hits](KSFinalRjTight.lean) 和 [universal_cutoff、standard_required](KSFinalRjMinimum.lean) 证明最小统一截断上界为 $EH$，在这一上界内，$E/2<e\le E$ 每一项都必须出现，且可只用这些项。
* [fits_of_menu、menu_of_fits](KSFinalRjSlots.lean) 和 [exact_caps](KSFinalRjCap.lean) 给出每位置有独立上界时的充要条件。将上半段整数覆盖到各位置，各位置所分到的整数的最小公倍数乘 $H$ 必须不超过该位置上界。可任意去掉重复分配。空组的最小公倍数为一，每个所列位置都要实际使用。若允许位置闲置，可先在候选位置中取子集。

对 $h=1$，几何手证中的同一组次数至多 $D$ 的有限态射足以强制全部条件。对一般 $h$，两份幂塔已给出最大深度的必要性，未证明每个分歧阶都能由同一变量预算实现。几何中选择直线、控制真实分歧和垂直分量的步骤未纳入 Lean。[整循环应用](../PolarBridge/CYCLES.md)也仍为手证。

## 回放

在本目录运行 `python -B verify.py`，可用 `--packages` 指定数学库依赖目录。Lean 4.37.1 单线程 `--trust=0`，警告视为错误。重编十个证明模块和一个审计模块，检查 52 个声明，允许公理仅 `propext`、`Classical.choice`、`Quot.sound`。[只读观察器](PATHS.txt) 检查 84 条证明路径，再由 `leanchecker --fresh KSFinalRamifiedJetCheck` 回放。见[核验记录](verified.txt)。
