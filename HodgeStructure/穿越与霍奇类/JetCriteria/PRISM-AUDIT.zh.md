# 二次中卷积的交叉同态与不可约性。Lean 核验边界

[源码与核验包](./PrismProof/PrismAudit.lean)，总入口 [Prism.finite_linear_data](./PrismProof/PrismMain.lean)。[完整记录](./PrismProof/AUDIT.txt) 的 SHA256 为
`af6e8835b9565cd1ea6d5fa11a5aac705c6856e472d669e4399aa906d82002a1`。

* Lean 4.37.1，单线程，`--trust=0 -j1 -DwarningAsError=true`，固定依赖版本见 [verify.py](./PrismProof/verify.py)。十一份本地模块在空临时目录重编通过，四十四份声明只用标准三公理范围，总入口至其余四十三份定理的证明项引用路径全部检出。本地逐模块回放及 `leanchecker --fresh PrismAudit` 通过。
* 给任意有限有序位置集、特征异于二的域及有限维向量空间，各点输入一枚可逆线性变换。假设逆变换族共同不可约，维数不等于一。给按序不重复的全部位置。由 [394](./394-reflection-cocycles.zh.md) 中的移动规则得到作用，总入口证明相应空间不变、无非零真不变子空间，有限处各变换与单位之差的秩、何时为对合或偏差平方零，以及 [396](./396-reflection-descent.zh.md) 的整圈公式。
* 维数公式覆盖 [398](./398-reflection-k3.zh.md) 的无穷谱退化。以 $G$ 表示无穷变换，$L_i=\operatorname{im}(g_i-1)$，核验所得维数为 $\sum_i\dim L_i-\dim\ker(1+G)$。证明直接把各行的张成与存在首尾互为相反的递推解之条件等同，再用闭解对初值的核和满秩边界公式。这里没有把无穷条件手证作为输入假定。

在这些输入维数下代入得到 $35+27=62$、$70-49=21$ 及 $70$。原曲线的单值输入、交叉同态的拓扑解释、几何分解、李群识别和霍奇及代数类结论仍是手证。源码证明的是这一部分的统一线性推导。
