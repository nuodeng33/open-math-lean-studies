# 一份三次支撑如何补出全部混合幂

从[两参数的四角重排](../RealPairs/02-switch.md)出发，现将辅助的阿贝尔八维簇也放入目标。一次字母 $L_{ij}=P_i\otimes Q_j$ 同时占用两个位置。允许的有序对自然成为一张图。

## 主要结论

1. [森林里的全部旋量角](./01-forest.md)。单个实二次行内的非 CM 独立参数，每条边有指定四张量即可给森林上全部混合幂的有理普通霍奇结论。可从第 615 份第一节的几何手证出发。
2. [只问星形乘积的三次支撑](./02-star.md)。已知上述边上的四位置重排，全图的普通、广义霍奇结论等价于只给星形乘积的若干三次分量找余维一支撑。每个未出现的无序对只用一份指定分量。
3. [三张实际 K3 的传递](./03-triangle.md)。若另有指定 Kuga–Satake 对应，只需三曲面乘积内的特定六次类。一次缩并的实系数为 $-2$，取决于配对符号约定。
4. [三行实际应用](./04-rows.md)。在明确列出的两份外部预印本下，实二次域为 $\mathbb Q(\sqrt2),\mathbb Q(\sqrt3),\mathbb Q(\sqrt5)$ 的指定三行，取全实自同态域恰为该行实二次域的曲面，允许秩六、八和任意跨行混合幂，还可加入对应的 Kuga–Satake 簇及其等源因子，得到有理广义霍奇支撑。
5. [杯积与缩并的差别](./05-notes.md)。路径长度任意增长，在一次幂上就出现任意高次的杯积不可分量，同一方向允许缩并后只需逐段四线，每段恰好一次。
6. [单行特殊点](./06-special.md)。允许 CM 半参数时，普通结论保留，广义结论给出平方类独立的范围。保留与上文相同的外部几何输入。

第四、六份使用 [2026 年 9 月 30 日指定 K3 对应定理](https://raw.githubusercontent.com/openai/math/main/preprints/Algebraic-Kuga-Satake-correspondences-and-Hodge-conjectures-on-a-K3-quadratic-locus-September-30-2026/build/paper.tex)和 [rStation 165 定理 A](https://rstation.ai/problems/hodge_conjecture/papers/165)。没有把它们的证明纳入本地端到端核验。没有使用已撤回的十月 K3 乘积稿。有关先行工作的区别见[第 5 份](./05-notes.md)。

## Lean 检查了什么

* [Parity](./KSFinalRtParity.lean)、[Forest](./KSFinalRtForest.lean)、[Edges](./KSFinalRtEdges.lean) 给任意有限指标集上的奇偶矩阵分解与森林逐边合成。
* [Star](./KSFinalRtStar.lean) 从缺失角填入两份二元交替型，核对抽回和三角的缩并，并调用 [RealPairs](../RealPairs/KSFinalRmSwitch.lean) 的重排恢复。
* [Packing](./KSFinalRtPacking.lean) 与 [Charge](./KSFinalRtCharge.lean) 构造实际左右指标间的等势，允许一侧先添加偶数枚位置，处理有符号净次数。
* [Third](./KSFinalRtThird.lean) 核验三行有理迹型坐标；[Length](./KSFinalRtLength.lean) 检查任意长路径的首末相容和所列付费规则下的最少数。

Hodge 群、Clifford 实现、周期、几何对应与余维支撑仍为数学手证。一般有理霍奇猜想仍未解决。

回放需保留相邻的 [RealPairs](../RealPairs/README.md) 目录。运行 `python verify.py --packages /path/to/.lake/packages`。Lean 4.37.1 以 `--trust=0 -j1 -DwarningAsError=true` 重编并执行 `leanchecker --fresh`。详见[声明审计](./KSFinalRealTreeCheck.lean)、[证明依赖](./PATHS.txt)和[回放记录](./verified.txt)。
