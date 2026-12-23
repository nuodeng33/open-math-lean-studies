# MF-01 的间隙变化与结构竞争

**结论是负的。** 三条构造的预算上界会交替领先。按 MF-01 允许的全部实权重和原始绝对误差，这个现象不能证明跨间隙的内禀结构优势。这里有一个直接涉及三条路线的反例和一个更一般的极小极大定理。

## 三条路线确实切换

下表比较到达同一中间间隙 $103/108$ 的乘法成本上界。每一行的赢家都严格胜过另外两条公式的所有合格索引。共同的尾部成本是 $8k$。

| 输入间隙 $\delta$ | 领先的构造 | 准备成本 |
|---|---|---:|
| $1/2$ | direct | $6$ |
| $2^{-512}$ | Chebyshev | $650$ |
| $2^{-2^{100}}$ | lag | $2^{100}+3260$ |

固定总预算 $M$ 和尾部迭代次数 $k$，只要 $M\ge6+8k$，就能预先选择**一个稳健分量、其中一个实际程序和一个统一误差界** $\varepsilon<\operatorname{accuracy}(k)$，覆盖三条路线中任意一条在这个预算和精度下能认证的全部间隙。该结论对 P1 中原始权重的每个连续半代数满射表示都成立。取 $M\ge2^{100}+3260+8k$ 就同时覆盖表中三行。证明只用符号不等式，无需构造如此大的参数数组。

表中的三个数是充分上界。共同预算的结论不要求同一电路在三处同时消耗三个不同的最小门数。若将节省下来的预算投入尾段，$k$ 也随间隙改变。Lean 对这条规则给出了固定接线下按 $k$ 选取的稳健权重 $z_k$。

## 检查哪些结论

| 数学结论 | Lean 入口 |
|---|---|
| 每个预算只用一张图，完整保留可行多项式、容差与逐点预算集合 | [Circuit](Lean/SignCompetition/Circuit.lean) · [Budget](Lean/SignCompetition/Budget.lean) |
| 任意非空间隙集上的固定程序与自适应程序有相同的最坏误差下确界 | [Gaps](Lean/SignCompetition/Gaps.lean) · [Competition](Lean/SignCompetition/Competition.lean) |
| 全预算 P0 有限覆盖、P1 最小值与原 MF-01 一致 | [Geometry](Lean/SignCompetition/Geometry.lean) · [Presentations](Lean/SignCompetition/Presentations.lean) · [Selection](Lean/SignCompetition/Selection.lean) |
| 三路线共同预算反例，包括严格余量与同一稳健分量 | [Margins](Lean/SignCompetition/Margins.lean) · [RouteSelection](Lean/SignCompetition/RouteSelection.lean) · [Switching](Lean/SignCompetition/Switching.lean) |
| 四门时同一个原始稳定分量、同一个 P1 表示中的稳健分量都能逐点逼近全部间隙的最优值 | [Profile](Lean/SignCompetition/Profile.lean) · [Bridge](Lean/SignCompetition/Bridge.lean) |
| 零门时，冻结权重造成精确的 $1/8$ 最坏额外误差。改变表示还能人为制造两个分量 | [Zero](Lean/SignCompetition/Zero.lean) · [Artificial](Lean/SignCompetition/Artificial.lean) |

对任意非空 $D\subset(0,1)$，记 $a=\inf D$。下式使用双侧极限定义 $E_M(0)=1$。

$$
\inf_{p\in\mathcal F_M}\sup_{\delta\in D}\mathcal E_\delta(p)
=\sup_{\delta\in D}\inf_{p\in\mathcal F_M}\mathcal E_\delta(p)
=E_M(a).
$$

这里的 $\mathcal F_M$ 是全部可行多项式。特别地，当 $a=0$ 时，任何有限预算都无法在全部间隙上统一达到小于 $1$ 的误差。对任意预算，最坏情形等式允许所选分量依赖整个 $D$。它本身不保证同一分量逐点最优。

[证明笔记](PROOF.md) 逐项给出定理的量词、模型和依赖。[四门分类](FOUR.md) 与 [一般预算的分量论证](GENERAL.md) 给出进一步的经典证明。**四门所有原始分量的精确计数、一般预算下每个原始分量都保留全部逐点下确界，未做完整的 Lean 形式化。** 这里没有断言一般预算的最优权重可随 $\delta$ 连续选择。

## 本地复核

本目录以 [MF-01 基线](https://github.com/nuodeng33/open-math-lean-studies/commit/672fbd9bd4749a4c46a0e2e7419a63cb2ad3377a) 为父版本，直接依赖同一检出中的 [SignBudget](../SignBudget/Lean) 和固定提交中的 [StructureCompetition](https://github.com/nuodeng33/open-math-lean-studies/tree/33b417a6821d34a284b3c8b116e5612eaff7d356/StructureCompetition/Lean)。两个工程共用 Lean 4.37.1 与相同的 Mathlib 提交。原来的 SignBudget 文件不需要修改。

使用 Python 3.11 或更高版本、Git 和 Lean 工具链，从仓库根目录运行

```sh
cd SignCompetition/Lean
lake exe cache get
python3 -u verify.py
```

已有匹配的本地依赖与 Mathlib 缓存时，可直接运行验证脚本。另可从仓库根目录运行 `python3 SignCompetition/check_coordinates.py`，用有理数抽查一般预算证明中的坐标等式。参见[验证和独立审读记录](REVIEW.md)。
