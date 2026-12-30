# 同一份四次循环能供应多少个例外方向

考虑由 $N=\mathbb Q(\sqrt2,\sqrt7,\sqrt{-(3+\sqrt2)})$ 分裂的四种简单 CM 阿贝尔曲面。对任意三种各取一份作乘积 $X$。其中四维有理霍奇类商空间 $\mathcal E_X$ 消去全部除子乘积。

## 最直接的一条结论

[三十二维旋量模型中的四次张量](../../KSFull/README.md)记作 $z$，所在阿贝尔簇记作 $Y$。选准要最后调整的单个曲面，另外两个曲面到 $Y$ 的同态**可任意预先固定，只需各自非零**。在最后一份同态上，$z$ 的拉回模除子乘积给出满射到 $\mathcal E_X$ 的有理线性映射。核是最后一个 CM 域上的一条直线。两枚基同态至少有一枚成功。一个非零商类就能通过一次态射和极化缩并供应全部混合幂。

* [指定有理模型和四个曲面](./01-carrier.md)
* [一份真同态的同时拉回](./02-witness.md)
* [缩并、杯积和缺失的来源](./03-cost.md)
* [先行文献和两条独立输入](./04-status.md)
* [任意固定前两份，最后两次试验](./05-two.md)

三组精确数值各有自己的操作范围。张量单项式的两组有向差数为 $x,y$，每份给定四次输入计一次，允许极化缩并时最低数为 $\max(\|x\|_1,\|y\|_1)/2$。对同一幂只用普通杯积时，统一生成余维为三，一次幂上只需二。若只用阿贝尔簇的一次上同调供应去扭后的权一结构，三种曲面之外还必须补第四种，需额外两维。

## 依赖边界

[一般 CM 霍奇预印本](https://github.com/openai/math/tree/main/preprints/The-rational-Hodge-conjecture-for-CM-abelian-varieties-October-6-2026)已经声明更广的 HC 与 GHC 结果。[van Hoften–Sempliner 的证明](https://hexagonmath.org/2610.00259v2)也处理一般 CM-HC。本组的证明未取两者为输入。给定 $z$ 的拉回计算不假设 $z$ 代数。主路径将它转成真实代数循环使用[第 615 份第一节](../../615-八维二次空间的两类半旋量在代数对应中相遇.md)的几何手证。第四份另说明如何从九月的指定 Kuga–Satake 对应出发绕开该几何输入，获得一份共用的四次循环。

下表的 Lean 验证没有涵盖上述几何输入或一般有理霍奇猜想。尤其是几何对应、阿贝尔簇的等源分解、右模在共轭下的下降、群表示与张量运算的几何实现仍须数学审阅。

| 文件 | 核验对象 |
|---|---|
| [Trace](./KSFinalSnTrace.lean) 与 [Carrier](./KSFinalSnCarrier.lean) | 八维有理二次式的实际线性等距和逆。域与坐标的识别为手证 |
| [Visible](./KSFinalSnVisible.lean) 与 [Orbit](./KSFinalSnOrbit.lean) | 两组四列的整数平衡方程、有向坐标上的二面体置换、两表点积和缺失标记 |
| [Recipes](./KSFinalSnRecipes.lean) 至 [Exact](./KSFinalSnExact.lean) | 任意允许标记集合，每一组至少两种，收费四次项的精确最少量与无抵消的六次生成 |
| [Edge](./KSFinalSnEdge.lean) | 三曲面标记上的实际六次锐例、两份四次费用和普通乘法下的困难 |
| [Shared](./KSFinalSnShared.lean) 与 [Sparse](./KSFinalSnSparse.lean) | 有限多项式共同整数见证，以及仅用张满条件的测试上界 $8^2(8+\binom82)=2304$ |
| [Two](./KSFinalSnTwo.lean) 与 [Blocks](./KSFinalSnBlocks.lean) | 由反向不重合及相等沿轨道传递推出两次试验、全部独立读数满射、各块均非零的核向量 |

2304 的一般上界只用读出向量张满。将每个四次域上的二元同态基看成有理八元基。两个单独的槽各从八枚中取一枚。重复的那一侧取一枚，或取不同两枚的和。若所有这些测试都为零，对重复侧作极化，再对两个单槽用线性张满，则两个匹配的四次式恒零，与第一份匹配系数非零矛盾。第五份借助四元数结构把这一步缩短到任意固定前两份后只检验两枚。

## 本地回放

在本目录运行 `python verify.py --packages /path/to/.lake/packages`，使用脚本固定的 Mathlib 及依赖版本。分别见[声明审计](./KSFinalSpinNormCheck.lean)、[证明路径](./PATHS.txt)和[回放记录](./verified.txt)。脚本以 Lean 4.37.1、`--trust=0 -j1 -DwarningAsError=true` 在临时目录重建本组，检查声明公理上界和指定的实际证明依赖路径，再调用 `leanchecker --fresh`。
