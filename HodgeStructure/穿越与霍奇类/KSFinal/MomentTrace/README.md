# 在逐阶改变的实现中恢复有限支撑

这里把[整次数恢复](../PolarBridge/MOMENTS.md)、[最低有理支撑次数](../PolarBridge/HANKEL.md)中的若干实际代数步骤写成 Lean 4.37.1。[一条最坏深度等式](THRESHOLD.md)另给出上下界证明及其精确例子。

## 可直接检查的数学内容

* [整重数](KSFinalMtBasic.lean)与[只剩一维块](KSFinalMtScalar.lean)。给一份满射到矩阵代数直积的表示。若带整数重数的差迹在原环上通过一份交换环映射因子化，则每个阶大于一的块重数差都为零。证明实际代入三枚矩阵单位。分裂商满射与重数的输入来自几何手证的合成列步骤。
* [无极点的有限代数](KSFinalMtOrder.lean)。对 Noether 整环中的乘积配对，只要配对非退化，且有限多个单项式允许清分母后张成，则所有带整矩的元素通过有限组读数嵌入有限自由模，给出有限性。
* [幂等元严格提升](KSFinalMtIdem.lean)。在允许不交换的环中，显式迭代将幂零幂等误差消至零，保持指定商中的原像。
* [固定位置和有理下降](KSFinalMtAverage.lean)。对有限群作用，固定方程的求和位置，平均权重的共轭值。无须群保留特化分组。最后用取值为一的有理线性泛函给每个轨道一个有理系数，允许原公共倍数只在扩域中非零。
* [截断矩阵定理](KSFinalMtHankel.lean)。给幂级数环模 $t^{n+1}$ 上多项式泛函。全部单项式的 $r+1$ 阶子式严格消失时，只要 $j(r+1)\le n$，第 $j$ 阶的有限维非退化乘积配对商的向量空间维数便不超过 $(j+1)r$。其中[全部行列延拓](KSFinalMtRows.lean)、[非退化乘积配对](KSFinalMtDual.lean)、[高阶子式](KSFinalMtDiscriminant.lean)、[最高系数对偶](KSFinalMtJetTrace.lean)及[幂零算子的长度](KSFinalMtLength.lean)均在证明链中。输入包括低阶配对商及其非退化性，并未把子式条件变成预设的秩分解。
* [严格阈值](KSFinalMtCritical.lean)。在同一份实际截断环上，给任意多对真实评价点。第 $j$ 阶矩的最高位含任意大的单位阵，但高阶测试的所有 $h$ 阶子式同时为零恰好是 $n<jh$，此处 $h$ 不超过评价点对数。形式化包括[多元多项式的移动点求值](KSFinalMtMotion.lean)，与任意点列的口头类比无关。

## 复核

在含 [RamifiedJet](../RamifiedJet/KSFinalRjBasic.lean) 的同一父目录下保留本包，安装锁定的 Lean 与 mathlib 包后运行

~~~text
python verify.py --packages /path/to/project/.lake/packages
~~~

[脚本](verify.py)在空临时目录中重编本包十五个数学模块、一个审计入口及一份上游截断环定义。参数为 --trust=0、-j1、-DwarningAsError=true。逐项核对[六十四个声明](KSFinalMomentTraceCheck.lean)使用的公理是否仅含 propext、Classical.choice、Quot.sound，然后按[指定的四十六条证明项依赖](PATHS.txt)核验实际调用，并以 leanchecker --fresh 回放审计入口。依赖版本固定在脚本中。回执见 verified.txt。

## 范围

从完美复形构造矩、超积与逐系数换底、实际几何参数、平坦闭包、整 Betti 类传递以及完整极限等式均在上面的手证中。这里没有声称这些几何环节已经 Lean 端到端核验，也没有从有理性及霍奇型本身推出所需的矩阵秩界。
