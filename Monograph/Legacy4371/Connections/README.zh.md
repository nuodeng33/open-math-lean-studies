# 五门、六门与一般预算的连接证明

本目录把 [Legacy4371 的原始电路模型](../README.zh.md) 接到第五、六章。引用的研究稿均取 `084c682fdabdd61b3dacb44b6bfecb195a22f322`。完整公式、量词、声明行、公理和直接本地依赖可由 [逐声明台账](DECLARATIONS.tsv) 定位。每条以本页编号加完整 Lean 名标识。以下结果均已做 Lean 编译、公理检查及 `leanchecker` 重放。独立数学审计与独立盲审仍待办。

## 01-J 与 05-A 的补充

- [FullJacobian.lean](FullJacobian.lean#L52) 对 [degree32/classification.md 第 55–61 行](../../../MultiplicationBudget/degree32/classification.md#L55-L61) 中每一种真实电路，证明全部 35 个实权重到 33 个单项式系数的映射在提供的整数基点的导数矩阵秩为 33。先用采样的可微性和 Vandermonde 同构证明全映射可微，再将 [33 个活动方向](../MatrixCertificates/Degree32RankWitness.lean#L33) 的导数分解为矩阵乘积，应用秩不等式。没有把非空开像当作欧氏稠密。
- [UniformUpper.lean](UniformUpper.lean#L187) 给出 [KHAN-SIEVE §1](../../../MultiplicationBudget/general-degree/KHAN-SIEVE.md#L15-L69) 的基础有理计数界。任意预算 m ≥ 3、任意 r ≥ m²，所有恰 r 次实输出上存在一条非零有理系数恒等式。前三门压缩低次系数，后续允许任意升次和抵消。因此 d(m) ≤ D(m) < m²，实数亏损严格为正。尚未在此证明十门起的 m(m−1) 强界。
- [FiniteWindows.lean](FiniteWindows.lean#L173) 把同一步骤用于 [TYPICAL-COST §§2–3](../../../MultiplicationBudget/general-degree/TYPICAL-COST.md#L94-L169) 的一部分输入。在内核内证明七门的 47、48 次和八门的 62、63 次输出各自满足非零有理系数恒等式，得 D(7) ≤ 46、D(8) ≤ 61。计数已足够的分支允许后续任意程序，计数不足的分支再用翻倍界或核查严格增长，终点检查所有旧枢轴。研究稿中更紧的 44、56 尚待补齐。

## 05-A 的小预算与通用构造

[SmallBudgets](SmallBudgets.lean#L28-L52) 证明 m 从 0 到 5 时，d(m) 和 D(m) 分别同取 1、2、4、8、12、20，因而 g(m) = 0。前三个正预算的上界由翻倍得到。[四门上界](FiniteWindows.lean#L161) 先用一般计数得到 D(4) < 16，再排除 13、14、15 次。正预算的代数表项见 [BELLMAN 第 3–13 行](../../../MultiplicationBudget/general-degree/BELLMAN.md#L3-L13)。

[GeneralChain](GeneralChain.lean#L53-L107) 对任意正整数 k 和恰 4k 次实多项式，给出 k+1 门的精确构造。因此 d(k+1) ≥ 4k。这里在 [DOUBLE-CHAIN §2](../../../MultiplicationBudget/general-degree/DOUBLE-CHAIN.md#L43-L86) 的末两门取完整低次空间，使用 [TWO-HOLES §1](../../../MultiplicationBudget/general-degree/TWO-HOLES.md#L48-L79) 的平方差思路。前 k−1 门准备至多 k 次的全部幂。将目标归一为首一 y，取两次 [无穷远平方根的多项式部分](OneHoleRoot.lean#L56)，先令 R = J² − y 低于 2k 次，再令 W = K² − (J + R) 低于 k 次。第 k 门借 Xᵏ 的商余分解得到 J，下一门算 (J−K)(J+K)，加 J 和 W 后恢复 y。该推导仅给出这一个完整空间构造，未证明一般链判据或所有缺口历史。

## 06-5，五门上界与实数构造

[DegreeTwenty.lean](DegreeTwenty.lean#L19) 证明对每个恰 20 次实多项式 p，存在实数 c，使每个实数 t ≠ c 对应的 p + tX⁹ 都可精确用五门计算。因此可在固定次数下任意逼近 p。这里未断言例外参数实际不可达，也没有断言每个 20 次多项式都精确五门可达。结合 [五门有理上界](FiveUpper.lean#L221) 得 [d(5) = D(5) = 20](DegreeTwenty.lean#L94-L98)。

构造源于 [TWO-HOLES 第 34–44 行与 §5](../../../MultiplicationBudget/general-degree/TWO-HOLES.md#L305)，专取该文的 d = 5。这里直接处理任意次高系数，省去平移步骤。推导顺序如下。

1. [OneHoleRoot](OneHoleRoot.lean) 将实目标归一为首一 y 后，从 X¹⁰ 开始逐次消去高行，得到首一 J，R = J² − y 的次数至多为 9。改变目标第 9 次系数保留同一 J，只有一个扰动值会使 R 的 9 次项为零。
2. [OneHoleSign](OneHoleSign.lean) 选择正参数 u，构造 K 的五个低次系数。令 t = 1/u，将各行按 t 的次数归一。t = 0 处的判别式等于 R₉²/28，严格大于零。由连续性得到有限可用参数，完全使用实数推理。
3. [OneHoleSpace](OneHoleSpace.lean) 给出前三门的实际生成空间。任意次数至多为 5 且满足 p₃ = a p₄ + b p₅ 的向量均可免费读出。[OneHoleQuadratics](OneHoleQuadratics.lean) 核对五次多项式平方的各高行。[OneHoleMean](OneHoleMean.lean) 选定 N 的二次项，使最后一条缺失行关于 N 的一次项的斜率为 2，得到 M、N 和 J − M² + N² 的可读性。
4. [OneHoleSolve](OneHoleSolve.lean) 核对 K 以及 J + uR − K² 的可读性。第四门用 (M−N)(M+N) 得 J，最后一门用 J 加常数和 K 的两个线性组合得到 y，输出缩放免费。全部五门通过同一个 `MultiplicationBudget.Computes` 谓词见证。
5. [FiveUpper](FiveUpper.lean) 针对 r > 20 用翻倍界排除非增长分支，前三门按缺失次数记录修正参数，最后两门按因子规范化计数。有限递归用内核判定，图表到真实程序的覆盖由 [certify](FiveUpper.lean#L117) 证明。该论证对应 [BELLMAN 的五门表项及定义](../../../MultiplicationBudget/general-degree/BELLMAN.md#L3-L13)，没有形式化该文的整张动态规划表。

## 06-D 至 06-T，具体相对闭包

[LocalConvexityBridge](LocalConvexityBridge.lean) 导入本批直接编译的 [第六章原算术模块](../../Lean/LocalConvexity.lean)。`MF25.LocalConvexity.Circuits.Targets r` 是最高系数非零的子空间，`E m r` 是其中用至多 m 门得到的向量，`H m r` 是相对闭包的补集。`Gap m r` 精确表示 H 非空。

- [image_E、mem_relative_closure、no_gap_iff](LocalConvexityBridge.lean#L26-L45) 将相对闭包与核心的实同次稠密谓词连接。[maximum](LocalConvexityBridge.lean#L50) 在任意预算成立，无需假设可达次数向下封闭。
- [degree_six](LocalConvexityBridge.lean#L70) 无条件给出 d(6) = 32 − 2ε₆、g(6) = 2ε₆，ε₆ 是 32 次相对缺口非空的指示量。[gap_region_six](LocalConvexityBridge.lean#L81) 证明该开缺口恰为最小成本七的目标的相对内部。
- [inputs_iff](LocalConvexityBridge.lean#L126) 将原 `Inputs Gap d` 等价缩减为下表五项。它们仍是证明义务，均未作为公理。第一条局部凸性等价只需七门输入，见 [first_of_seven](LocalConvexityBridge.lean#L154)。[联合条件与候选三元组](LocalConvexityBridge.lean#L175-L185) 仍需七门、八门两组。此处没有证明任何未决的缺口蕴含。

|预算|待证稠密|待证非稠密|原稿|
|---|---|---|---|
|七|42 次|43 次，另需 45 和 46 次|[SEVEN-42](../../../MultiplicationBudget/general-degree/SEVEN-42.md)、[SEVEN-FLAG §1](../../../MultiplicationBudget/general-degree/SEVEN-FLAG.md#L16)|
|八|55 次|57 至 61 次|[EIGHT-55](../../../MultiplicationBudget/general-degree/EIGHT-55.md)、[BELLMAN](../../../MultiplicationBudget/general-degree/BELLMAN.md)|

## 05-D，第二项的准确形式

[SecondTerm](SecondTerm.lean#L15-L32) 用实数减法定义 Δ(m) = m² − d(m)，与 g(m) = D(m) − d(m) 满足 Δ(m) = m² − D(m) + g(m)。这样在小预算时也没有自然数减法截断。T = log₂ m，V = log₂ T。极限沿自然数预算趋向正无穷。

[分式、二项展开及有界余项](SecondTerm.lean#L68-L148) 证明 [SECOND-TERM 式 (1)](../../../MultiplicationBudget/general-degree/SECOND-TERM.md#L3-L16) 三种表述等价。分别为 Δ 与 m²/(T+V) 相差 O(m²/T²)，Δ 与 m²/T − m²V/T² 相差 O(m²/T²)，以及 m²/Δ − T − V 有界。[SecondTermInputs](SecondTermInputs.lean#L104-L143) 还证明两项几何阈值条件的合取等价于二项式。若 [GENERAL-TAPERED 的精确全覆盖](../../../MultiplicationBudget/general-degree/GENERAL-TAPERED.md#L3-L8) 和反向有理系数障碍均成立，则这两项条件随之成立。实阈值下取整可能损失的一次由误差尺度吸收。**几何构造、反向抽样估计本身及 05-D 无条件主定理均未在此证明。**

## 重建

在上一级目录依照 [核心重建说明](../README.zh.md#从干净目录重建) 操作。[check.py](check.py) 从原样的 `LocalConvexity.lean` 编译所需对象，不在原件旁写入文件。这个源文件尚未声明 `module`，连接和审计文件也使用兼容的普通导入。其余数学文件使用新模块系统。来源哈希、核心源码指纹、重放范围和公理统计见 [AUDIT.json](AUDIT.json)。18 个重放模块含 16 个连接文件、算术原件和审计文件，124 条具名证明中有 7 条来自原件，总计 456 条常量逐项执行公理检查。
