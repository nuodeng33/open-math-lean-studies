# 实乘法域之间的关系决定最低来源次数

**主结论。** 对一族超越秩六、有实二次乘法的 K3 曲面及其伴随阿贝尔四维簇，考虑幂中的每份有理不可约 Hodge 结构。将其发生次数、允许任意阿贝尔簇后的最低发生次数，以及全部 Hodge 型给出的最低可能次数分开计算。跨参数重排可以消去第一重差距。第二重差距恰是平方根换号所给二进制线性码的一个带权距离，即使任意更换阿贝尔簇也不能消除。

**最小的三域例子。** 实乘法域为 $\mathbb Q(\sqrt 2),\mathbb Q(\sqrt 5),\mathbb Q(\sqrt{10})$。每一个真子族都有全部幂的最低次数代数来源。三者合并以后，原曲面乘积有维数 108 的一份结构，去一层后的 Hodge 数为 $(9,18,54,18,9)$，不能在任何阿贝尔簇的四次上同调中出现。其投影确实代数，整个三曲面族的普通霍奇猜想在所有幂上成立。**这没有推翻广义霍奇猜想。**

**实际支撑。** 对实二次乘法域相同的两个独立参数，存在真正供应互补部分的不可约除子。其解消中必有六个不来自原除子普通上同调的全纯二式，且能在奇异集上方一枚光滑分量中一起检出。同一张曲面的平方已有三枚的例子，只用秩六的现有代数对应定理。

## 阅读顺序

1. [三个不同的来源次数](./01-three-levels.md)和精确带权距离。
2. [三张实际 K3](./02-three.md)及四次来源缺口。
3. [任意多处才首次出现的缺口](./03-codes.md)。可用真实 K3 曲面实现任一投影到一两个位置均满的二进制线性码。
4. [一般光滑射影来源的强制条件](./04-saturation.md)。三张曲面若能补上这一层，只能取一个至少有九枚全纯四式的来源，或两个各至少有十二枚全纯二式的来源。
5. [普通上同调为什么不够](./05-support.md)。用带支撑首陈类、逐位置的 perverse 分量及仿射消失控制实际除子。
6. [一枚不可约三维对应与真除子](./06-actual-divisor.md)。自身与异参数时最低阿贝尔维数分别为四与八。
7. [在奇异集上方一枚光滑分量检出](./07-exception.md)。

## 数学状态

[Abdulali](https://arxiv.org/abs/math/0410024) 已证明有效 Tate 扭转未必能在任意阿贝尔簇的上同调中出现。这里采用实二次乘法 K3 和它们的成对转移，精确计算同一族上该现象所在位置及其幅度。没有主张这类现象为首次发现。三域示例及任一域一个参数的实现只需 [Floccari 定理 3.5、5.11](https://arxiv.org/pdf/2501.02315#page=26) 等现有工具。同域多个独立参数的完整几何上界另依赖[两条明确的输入路径之一](../RealPairs/02-switch.md)。

这组不是一般有理霍奇猜想的证明，也尚未给三域例子的有效扭转造出非阿贝尔几何来源。

## Lean 边界与回放

* [Labels](./KSFinalRcLabels.lean) 与 [Letters](./KSFinalRcLetters.lean) 证明全部权重的距离公式及从任意两坐标可同时实现到一次来源的普遍下界。
* [Assembly](./KSFinalRcAssembly.lean) 实际调用 [RealPairs](../RealPairs/KSFinalRmOptimal.lean) 的成组构造，合并跨域下界、最佳全族指标和带权距离。
* [Parity](./KSFinalRcParity.lean)、[Circuit](./KSFinalRcCircuit.lean) 与 [Defect](./KSFinalRcDefect.lean) 对任意有限长度的偶校验码证明真子集换号、第一次缺口及三域具体量值。Hodge 数的生成多项式独立核验。
* [Saturation](./KSFinalRcSaturation.lean) 与 [Small](./KSFinalRcSmall.lean) 证明任意多输入的最高权强制等式及三域例子的两种次数分拆。

域、Hodge 群、代数对应、支撑与解消论证均为手证，不在 Lean 核验范围。回放需保留相邻的 [RealPairs](../RealPairs/README.md) 目录。执行 `python verify.py --packages /path/to/.lake/packages`。详见[审计](./KSFinalRealCodeCheck.lean)、[证明路径](./PATHS.txt)、[回放记录](./verified.txt)。编译选项为 Lean 4.37.1 的 `--trust=0 -j1 -DwarningAsError=true`，最后执行 `leanchecker --fresh`。
