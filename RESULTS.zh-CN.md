# 研究成果与未决问题

2026 年 12 月 18 日更新。**MF-25 同次模型的最终取值仍开放。** [Lean 阅读导航](MatrixFormal/README.md)

## 外部认可与正式收录

- **IE-28：原猜想已否定，正式标记 Lean verified（2026 年 12 月 17 日合入）。** 对每个不少于 12 的阶段数，存在非空相对开节点集，使所有正实对角预条件矩阵对应的刚性极限谱半径具有统一正下界。最小失败阶数仍开放。目录维护方核对了原题对应性及公开内核重放记录。[官方条目](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/linear-systems-and-elimination/IE-28/README.md) · [合入 PR #457](https://github.com/ajt60gaibb/OpenProblemsInNLA/pull/457) · [论文 v2](https://doi.org/10.5281/zenodo.25295487) · [101 模块重放](https://github.com/nuodeng33/open-math-lean-studies/actions/runs/49884408109)。 本仓库亦被正式登记为 IE-28 的外部形式化声明源（external-statement-source），包含固定提交版本及 Lean 定理入口。[官方登记程序](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/tools/statement_inventory.py)。
- **MF-25：30 次精确乘法成本定理获 [Wolfram MathWorld 霍纳法则词条](https://mathworld.wolfram.com/HornersRule.html) 正文引用。** 这属于专业参考资料引用，不等同于期刊同行评议；32 次同次稠密性仍开放。
- **MAIS：** [#77](https://github.com/Math-for-AI-Safety/MAIS/issues/77) 将 [O2 预印本](https://doi.org/10.5281/zenodo.25079604) 列为先前研究，[#76](https://github.com/Math-for-AI-Safety/MAIS/issues/76) 讨论与 O6 的研究联系。这些交流不代表官方审核通过。

## MAIS 近期公开研究

[O1](https://doi.org/10.5281/zenodo.25085227) · [O2](https://doi.org/10.5281/zenodo.25079604) · [O3](https://doi.org/10.5281/zenodo.25079690) · [O4 v2](https://doi.org/10.5281/zenodo.25114486) · [O6 讨论](https://github.com/Math-for-AI-Safety/MAIS/issues/21) · [O8 非收敛反例](https://zenodo.org/records/25235939)。各项结论及形式化覆盖以对应论文和提交为准；不将候选成果标为已获 MAIS 官方认可。

## MF-25 还差哪一步

从 $1,x$ 出发，允许免费取已有寄存器的实线性组合，只计两个寄存器表达式相乘的次数。对次数恰为 $r$ 的实多项式，要求逼近它的六次乘法输出也恰为 $r$ 次，并在实系数的欧氏拓扑下收敛。记满足全体目标均可这样逼近的最大次数为 $d(6)$。Lean 已证明 **$d(6)=30$ 或 $32$**。决定答案还需要判断三类电路在 32 次实系数空间中的像的并集是否稠密。[原题](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/3de4136c98c213ce2ee322256b305e85d37c1d92/matrix-functions-and-stability/MF-25/README.md) · [Lean 中的定义和二择一定理](MatrixFormal/MatrixCertificates/MultiplicationDichotomy.lean) · [三类电路的等价命题](MatrixFormal/MatrixCertificates/MultiplicationClassifyResult.lean)

| 对象 | 已通过 Lean 的结论 |
| --- | --- |
| 次数恰为 30 的任意实多项式 | 最少恰需六次非标量乘法。[定理](MatrixFormal/MatrixCertificates/Degree30Result.lean) |
| 次数恰为 31 的任意实多项式 | 最少恰需七次非标量乘法。[定理](MatrixFormal/MatrixCertificates/Degree31Result.lean) |
| 指数函数在零点的 32 次 Taylor 多项式 | 这个指定多项式的最少次数恰为六，既有六次构造，也有排除五次的下界。[定理](MatrixFormal/MatrixCertificates/Taylor32Cost.lean) · [Taylor 预印本](https://doi.org/10.5281/zenodo.24690907) · [复现包](MultiplicationBudget/degree32/taylor_exp/Taylor32-reproduction.zip) |
| 32 次的全体目标 | 只需考察最后两次寄存器次数依次为 16→32、20→32、24→32 的三类电路，分别记为 A、B、C。每类像都包含实开集。并集的闭包能否覆盖全部目标仍待证明。[分类](MatrixFormal/MatrixCertificates/MultiplicationClassifyResult.lean) · [局部开集](MatrixFormal/MatrixCertificates/MultiplicationRank32Open.lean) |

换一种闭包，结论会变。如果先把**所有次数**的六次乘法输出放在一起再取实欧氏闭包，它包含每个次数至多 31 的实多项式。实 Zariski 闭包还包含每个次数至多 32 的实多项式。这排除了原论文猜想 5.2 实数部分在该环境闭包下取值 30。MF-25 对逼近序列有同次要求，仍保留上面的二择一。[环境闭包定理](MatrixFormal/MatrixCertificates/Degree31AmbientClosure.lean) · [论文草稿](MultiplicationBudget/degree30/manuscript.pdf)

## 其他题目与论文

- **MF-25 公开记录。** 六次乘法与环境闭包论文已存档于 Zenodo。上游 Issue #406 登记的是 MF-25 的部分进展，并单列了原论文环境闭包猜想的实数情形。[Zenodo 论文](https://doi.org/10.5281/zenodo.24690891) · [上游 Issue #406](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/406)
- **1 号，四节点配置法。** 对节点 $(q^3,q^2,q,1)$ 且 $1/3\le q\le1/2$，存在正对角矩阵 $D$ 使 $(I-D^{-1}A)^4=0$，其中 $A$ 由拉格朗日基函数的实际积分定义。任意四个不同正节点的情形仍开放。[Lean 定理](MatrixFormal/MatrixCertificates/Result.lean) · [论文草稿](MatrixResearch/manuscript.pdf)
- **2 号，七输入 ReLU。** 已有对受限整数门类的分离定理，以及更大无偏置整数网络类对任意有限实样本的匹配定理。是否存在同一个两隐层整数权重网络在所有实输入上计算两倍的最大值仍未判定。[定理与模型](ReluResearch/README.md)
- **后续队列。** 登记表共有 11 个目标。3 号之后是 1、2 号，再是三道 Wolfram Rule 30，最后是原 4–8 号。这里发布的是阶段研究成果；本次没有提交赏金申请。[题单与原始来源](RESEARCH.md) · [各题的已知边界](FRONTIERS.md)
- **FR-03，Paley 框架的列子集条件数。** 该题仍开放。[研究包](FR03PaleyResearch/README.md) · [原题](https://github.com/ajt60gaibb/OpenProblemsInNLA/tree/main/frames-and-matrix-designs/FR-03)。记录的内容是：标准 Gram/Seidel 约化，已逐条写清并经 Lean 检验，包括与一致的实二次型界等价；FR-03 若成立会推出什么；一个幅度有限的无条件推广，即在已有的等差支撑上再并任意一个规模至多 \(c\sqrt{p}/(1+\log p)\) 的集合，指数不变，Lean 中把 Heath-Brown–Pierce 与 Weil 的输入写成显式假设；一条以双线性 Paley 特征和为条件的定理；Weil 矩方法为什么过不了平方根量级的说明；以及只作为启发式下界的数值。约化本身不是新结果。第三轮去掉定理 4 的对数损失：任意部分的规模至多 \(\tau_r\sqrt{p}\)，其中 \(\tau_1\approx 0.2168\)，\(\tau_2\approx 0.1329\)。这两个数是渐近上确界，在小素数上并不有效。命题 6 把秩 2 广义等差集单向归约到仍开放的扭曲二维特征和假设 TB2。命题 7 处理较薄的秩 2 情形，推论 8 用 Freiman 的 2.4 定理处理小倍增集合。定理 5 的线性代数核心已在 Lean 中检验，Weil 与 Heath-Brown–Pierce 的输入仍是显式假设。[第三轮](FR03PaleyResearch/results_round3.md) 第四轮对一类结构走得更远：公共公差的若干等差数列，每段长度至多 \(p^{3/4-\delta}\)（即 \(\varepsilon<1/4\)），条件数趋于 1。这只是渐近结论，常数不显式，节省约为 \(\eta\approx\delta^2/4\)，来自高斯和补全加上 Burgess 的部分高斯和（或 Heath-Brown–Pierce 定理 1.4）。线性代数已在 Lean 中检验，特征和上界仍是显式假设。不同公差、秩 2 广义等差集、乘法子群与和集仍开放。早先把 \(9/16\) 说成该方法上限的话已撤回；那个指数只是原始 Heath-Brown–Pierce 路线的上限。[第四轮](FR03PaleyResearch/results_round4.md)
