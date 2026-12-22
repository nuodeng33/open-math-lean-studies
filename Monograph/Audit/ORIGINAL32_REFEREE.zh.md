# Original32 独立数学审查

**第三关通过。** 审查对象是 [Original32](../Original32/) 的四个 Lean 源及 `check.py`。按 `sha256sum *.lean check.py | LC_ALL=C sort -k2 | sha256sum` 得 `776055e30de591681f7b0a27f30455021afc9ba3ef084434ec1ab683a528bbb5`。审查未参与该包证明编写，独立核对原始依赖图、数学陈述与证明逻辑。本次未对 Original32 执行第四关的完整内核复现。

## 入口和传递闭包

研究版本 R 为 `084c682fdabdd61b3dacb44b6bfecb195a22f322`。`git show` 提取的 `MatrixFormal/MatrixFormal.lean` 的 Git blob 为 `a4e36fd5ef058ed26d2cfec5a27a4f255cdb73aa`。总入口 38 个导入中，第 4–33 行正是本包的 30 个乘法预算入口。其余八个为前三行的 `MatrixFormal.Bridge`、`MatrixCertificates.Result`、`MatrixCertificates.FullFourPencil` 以及最后五个 `MatrixFormal.Frontier` 模块，均在本包范围之外。

独立读取 R 的 `MatrixFormal/MatrixCertificates` 源，以这 30 行作起点递归追踪导入。再分别按四个迁移包的历史路径表建立逐模块对应，独立计算每个旧文件的 Git blob 和新文件的 SHA-256。157 份旧文件全部对应，映射单射。[Imports](../Original32/Imports.lean) 逐行保持这 30 个入口的顺序与对象。

|来源包|直接入口数|传递闭包模块数|
|---|---:|---:|
|Legacy4371 的 MatrixCertificates|14|120|
|Extensions|3|4|
|Generic32|10|23|
|Wires32|3|10|
|合计|30|157|

[Audit](../Original32/Audit.lean) 中的预期集合、旧图闭包映射和新图闭包逐项相同。对 157 个节点分别比较旧新可达集也全部相同。七个源增加了直接导入边，涉及 `Degree32BGeneric`、`Degree32TwoBranches`、`MultiplicationFivefold`、`MultiplicationFivefoldOcticGuard`、`MultiplicationFivefoldSlice`、`MultiplicationMonomialRays`、`Product24TwinOpen`。新增目标在旧图已间接可达。按 `module, original, git_blob` 三列、制表符分隔、模块名升序及 LF 独立重建的历史路径表 SHA-256 为 `f3c983700b6751d43dc415e8e158f29c6865842ecc07141f12aeb5576e03aeac`。

## 实分裂和复共轭的连接

核对原稿 `MultiplicationRank32Model`、`MultiplicationRank32Membership`、`Product24TwinModel`、`Product24TwinBridge`、`Product24TwinNeighborhood` 及 [Twin](../Original32/Twin.lean)。`MultiplicationBudget.Original32.actual_twins` 的邻域在完整 33 维实系数空间取。`common_head` 确定中心第 32 行为 1、第 31 行为 0。邻域还与第 32 行非零的开集相交，保证每个输出恰好 32 次。邻域内没有统一要求首一或中心化。

- 实分裂侧的 `splitPoly` 直接使用 `Rank32.wire .product24`，且 `wire_computes` 给出真实 `Computes (inputs ℝ) 6 p`。`w 11 ≠ w 15` 区分第五门两因子的线性项。之前的平方与乘积寄存器均无一次项。
- 两实参数化的 33 行相等，由两边 32 次上界及逐系数外延性推出整个多项式相等。`paired_lift` 把实平方和式映射到 \(\mathbb C[X]\)，再用 \(i^2=-1\) 恢复有序两因子。索引 11–14 与 15–18 逐项共轭，第 11 项的虚部恰为 \(b_{15}\ne 0\)。相同的首项与旧寄存器均实，故这些索引的解释和原电路一致。
- 这项结果给出一组实电路和一组共轭操作数。它没有给出两组实六乘法程序，也没有给出全局纤维数、最小乘法数或有序泛型次数的奇偶性。

## 五行投影和收缩

从原稿 `Degree32FiveCoefficients` 重建 [Rows](../Original32/Rows.lean) 的顺序。取 \(C=X^8+X^3,\ D=(X^4+1)C\)，实际六门族
\[
 D\{C(D+iC+jX^4+k)+mX^4+n\}
\]
的 \(23,24,15,16,7\) 行恰为
\[
 (6+3i,\ 1+i+j,\ 2j+2k,\ k+m,\ m+n).
\]
线性部分下三角且行列式为 6，首项 1、31 行为零。这说明 `actualB_image` 是全部实五元组上的满射。`test_rows_iff` 中谓词只允许依赖所列五行，无法据此推广到完整多项式像。

按上述顺序，`form` 依次将下标 \(1,3,0,2,4\) 代入原判别式。收缩族代入后精确为 \((\ell A)^2\)，故由连续性整个欧氏闭包保持非负。见证 \((6,1,0,0,-4)\) 的判别式为 \(-12\)，对应 \(i=j=k=m=0,n=-4\) 的实际 B 成员。严格负值集为非空开集，与收缩族闭包不交，却全部可由实际 B 的五行投影实现。`contracted_miss_realizable` 的结论仅在该投影空间，未把收缩族的缺口错误移植到真实 B 电路。

数值与导数的上游独立重放另见 [Wires32 盲审](WIRES32_BLIND.zh.md)。这里的新增连接通过代数恒等式、连续性、次数上界和原始计算模型完成，无额外数值假设。
