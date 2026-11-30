# 研究成果与未决问题

2026 年 11 月 30 日。**MF-25 同次模型的最终取值仍开放。** [Lean 阅读导航](MatrixFormal/README.md) · [计算证书与复算指南](MultiplicationBudget/degree32/parity/README.md)

## MF-25 还差哪一步

从 $1,x$ 出发，允许免费取已有寄存器的实线性组合，只计两个寄存器表达式相乘的次数。对次数恰为 $r$ 的实多项式，要求逼近它的六次乘法输出也恰为 $r$ 次，并在实系数的欧氏拓扑下收敛。记满足全体目标均可这样逼近的最大次数为 $d(6)$。Lean 已证明 **$d(6)=30$ 或 $32$**。决定答案还需要判断三类电路在 32 次实系数空间中的像的并集是否稠密。[原题](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/3de4136c98c213ce2ee322256b305e85d37c1d92/matrix-functions-and-stability/MF-25/README.md) · [Lean 中的定义和二择一定理](MatrixFormal/MatrixCertificates/MultiplicationDichotomy.lean) · [三类电路的等价命题](MatrixFormal/MatrixCertificates/MultiplicationClassifyResult.lean)

| 对象 | 已通过 Lean 的结论 |
| --- | --- |
| 次数恰为 30 的任意实多项式 | 最少恰需六次非标量乘法。[定理](MatrixFormal/MatrixCertificates/Degree30Result.lean) |
| 次数恰为 31 的任意实多项式 | 最少恰需七次非标量乘法。[定理](MatrixFormal/MatrixCertificates/Degree31Result.lean) |
| 指数函数在零点的 32 次 Taylor 多项式 | 这个指定多项式的最少次数恰为六，既有六次构造，也有排除五次的下界。[定理](MatrixFormal/MatrixCertificates/Taylor32Cost.lean) · [论文与证书](https://github.com/nuodeng33/open-math-lean-studies/releases/tag/taylor32-real-six-v1) |
| 32 次的全体目标 | 只需考察最后两次寄存器次数依次为 16→32、20→32、24→32 的三类电路，分别记为 A、B、C。每类像都包含实开集。并集的闭包能否覆盖全部目标仍待证明。[分类](MatrixFormal/MatrixCertificates/MultiplicationClassifyResult.lean) · [局部开集](MatrixFormal/MatrixCertificates/MultiplicationRank32Open.lean) |

换一种闭包，结论会变。如果先把**所有次数**的六次乘法输出放在一起再取实欧氏闭包，它包含每个次数至多 31 的实多项式。实 Zariski 闭包还包含每个次数至多 32 的实多项式。这排除了原论文猜想 5.2 实数部分在该环境闭包下取值 30。MF-25 对逼近序列有同次要求，仍保留上面的二择一。[环境闭包定理](MatrixFormal/MatrixCertificates/Degree31AmbientClosure.lean) · [论文草稿](MultiplicationBudget/degree30/manuscript.pdf)

## 本次实数分支留下了什么

在 A 类中，交换最后两个因子得到同一个输出。忘掉顺序后，可用两因子之差的一半的首项系数平方 $K$ 检查实点能否还原成实因子。以下计算分别研究有理目标、有限域中的一条目标直线，以及特征零下的一个无穷远坐标图。[Lean 中的实因子判据](MatrixFormal/MatrixCertificates/MultiplicationRealFactorDescent.lean) · [三个计算证书及复算入口](MultiplicationBudget/degree32/a_exchange/)

| 计算对象 | 精确结果及其适用范围 |
| --- | --- |
| 一个有理目标的部分逆像 | 在固定两项形状参数、约束到六次系数的系统中，证书给出 132 个互异复点。按 $K$ 分类，6 个为正实数，18 个为负实数，108 个非实。五次和三次残差仍须另加。[整数代入与隔根](MultiplicationBudget/degree32/a_exchange/rational_fiber/) |
| 特征 65,521 的一条参数直线 | 固定 $a=2$，让五次目标系数变化，水平分支的次数为 1,228，$K$ 的范数是一个 27 次多项式的平方。复算包括 1,535 个切片上共 202,620 个几何点的原方程和雅可比检查。此有限域结论不能决定实目标的可达性。[有限域证书](MultiplicationBudget/degree32/a_exchange/r5_line/) |
| 特征零下的一个无穷远坐标图 | 一般参数下恰有 27 条正则几何分支，$K$ 在每条上都恰好二阶趋零，五次残差有有限极限，且这些极限一般两两不同。其他无穷远坐标图以及三次残差的泛型行为仍未判定。[论证与符号证书](MultiplicationBudget/degree32/a_exchange/boundary_chart/) |

在 A 类逐步用目标系数替换源参数时，本分支的特征零计算记录给出的前三个中间次数依次为 9、32、132。再加入五次残差，已得到的范围是 1,228 至 1,398。下界来自可提升的简单解，上界来自通用方程的混合体积。这些数字针对不同的中间投影，不能相乘当作最终次数。本次公开复算包覆盖表中三项；它没有收录整条消元链的所有中间验证。

B 类已有的三个连续坐标交换给出泛型复次数 36、354、2,658。完整 B 映射还剩两次交换，其泛型次数的奇偶性仍未知。已公开的 314 个局部实分支为下界。在有序参数空间中，A 和 C 的交换对称性给出一般实目标上有限复纤维的偶性。三者都未给出共同空洞或全局覆盖。[B 类交换证书](https://github.com/nuodeng33/open-math-lean-studies/releases/download/mf25-degree32-sample-2048/B-field-exchange-2658.zip) · [314 分支证书](https://github.com/nuodeng33/open-math-lean-studies/releases/download/mf25-degree32-sample-2048/b-314-branches.zip) · [A、C 的 Lean 偶性定理](MatrixFormal/MatrixCertificates/MultiplicationSwapParity.lean)

要得出 30，一条充分路线是找到三类实像的并集的闭包遗漏的非空实开集。有限参数求解失败仍须排除参数发散时逼近目标的可能。要得出 32，需要证明该并集在所有实 32 次目标中稠密。上述计算已经纳入一个无穷远情形，两条路线均未走通。[开放集判据](MatrixFormal/MatrixCertificates/Degree32SevenCost.lean)

## B 类奇偶性算到了哪里

判定 32 的一条充分路线，是证明 B 类映射在稠密的实目标集上具有奇数个不同的复原像。非实原像成共轭对，因此每个这样的目标都有实原像。项目在特征零的一般纤维上计数，须保留重数及可能逃向无穷远的分支。相反，判定 30 可以通过一个非空实开集实现，只要证明其中所有目标都与三类六乘法输出隔开。[Lean 奇纤维判据](MatrixFormal/MatrixCertificates/MultiplicationOddFiber.lean) · [共同开集上的等价判据](MatrixFormal/MatrixCertificates/MultiplicationGenericExact.lean)

| B 类的算术记录 | 结论 | 证据类型 |
| --- | --- | --- |
| 132 个稳定赋值位置 | 129 个已有单独奇偶性。第 4、5 组的贡献之和为偶数，两组各自奇偶仍未知。合并后有 131 个位置计入小计，小计为奇数。第 1 组是稳定部分唯一尚影响总和的一项。 | 特征零论证、精确计算与[逐组账本](MultiplicationBudget/degree32/parity/checkpoint.json) |
| 第 21 组 | 已证明整组贡献为偶数。可能中心的一个坐标只能落在次数为 82、82、164、280 的四个不可约因子上。上界论证检查了 212 个锥，两条独立的精确计算核对了特征零原方程。 | [发布证书](https://github.com/nuodeng33/open-math-lean-studies/releases/tag/mf25-parity-checkpoint-20261130) |
| 非稳定部分 | 在指定筛查中，1,055 个互不重叠的区域已有 666 个排除。余下至多 389 个，其中 367 个通过现有必要条件，21 个求解超时，1 个达到枚举限额。每个区域可能含有零个或多个真实分支。 | 分区记录、求解回执和未决状态 |

因此，若以 $s_1$ 和 $n$ 分别记第 1 组与全部非稳定分支的贡献，则 B 类总次数满足 $D_B\equiv1+s_1+n\pmod 2$。两项仍未定。即使最终算出 B 类总次数为偶数，也仍需其他论证才能区分 30 和 32。本轮的稳定组与非稳定分区结论属于计算代数研究，最终取值尚无 Lean 证明。[证据范围与复算命令](MultiplicationBudget/degree32/parity/README.md)

## 其他题目与论文

- **MF-25 公开记录。** 六次乘法与环境闭包论文已存档于 Zenodo。上游 Issue #406 登记的是 MF-25 的部分进展，并单列了原论文环境闭包猜想的实数情形。[Zenodo 论文](https://doi.org/10.5281/zenodo.24666200) · [上游 Issue #406](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/406)
- **1 号，四节点配置法。** 对节点 $(q^3,q^2,q,1)$ 且 $1/3\le q\le1/2$，存在正对角矩阵 $D$ 使 $(I-D^{-1}A)^4=0$，其中 $A$ 由拉格朗日基函数的实际积分定义。任意四个不同正节点的情形仍开放。[Lean 定理](MatrixFormal/MatrixCertificates/Result.lean) · [论文草稿](MatrixResearch/manuscript.pdf)
- **2 号，七输入 ReLU。** 已有对受限整数门类的分离定理，以及更大无偏置整数网络类对任意有限实样本的匹配定理。是否存在同一个两隐层整数权重网络在所有实输入上计算两倍的最大值仍未判定。[定理与模型](ReluResearch/README.md)
- **后续队列。** 登记表共有 11 个目标。3 号之后是 1、2 号，再是三道 Wolfram Rule 30，最后是原 4–8 号。这里发布的是阶段研究成果；本次没有提交赏金申请。[题单与原始来源](RESEARCH.md) · [各题的已知边界](FRONTIERS.md)
