# 第五章独立数学审查　StableProfiles

研究版本为 `084c682fdabdd61b3dacb44b6bfecb195a22f322` 的 [COST-STABILITY.md](https://github.com/nuodeng33/open-math-lean-studies/blob/084c682fdabdd61b3dacb44b6bfecb195a22f322/MultiplicationBudget/general-degree/COST-STABILITY.md)，原件 SHA-256 为 `8d5e67e854285f30107ada2832ae5d915e541b8912afba5e3f17493a9d151558`。冻结的 13 源和 `check.py` 按文件名到 SHA-256 的排序紧凑 JSON 摘要为 `1fc6aff206c1f626a8db99808063bd52a5c0dfead097202c446317627a817d52`。

**结论**　任意普通门子族的费用、末端区间重叠和时间方向偏差通过第三关。覆盖原文 §1 的费用分析、§2 的末端区间估计及 §3 式 (7)(8) 需要的上界。局部计数、平坦度和分布界在后续包中处理。

`Row` 只要求 \(a<z\)，包括 \(a=0\) 及 \(z>2a\) 的提升，此时 \(x=1\)。`of_ordinary` 从每个所选时刻的完整旧枢轴集和 `LocalFlags.Selection` 建立 `Sample\)，要求早先选定的新增枢轴仍在后续旧表内。中间可任意执行特选门。费用 \(c_i\) 是任意实数上界，经过 `Selection.compare` 支配 `ReverseBounds.cost\)。选中枢轴两两不同从旧表保留和新行不在旧表推出。

1. `Price.affordable` 将旧枢轴上未被选择的行赋零价。对 \(z>2a\) 先在配对测试中将阈值截到 \(2a\)，不会改变成本或遗漏需检查的低行。低位单行上限 \(1/2\)，高位上限一，配对和至多一。由 `Price.sum_bound` 在每个门上合并。只选一方时仍满足价格条件。
2. 令 \(G_{ij}\) 为两末端区间的交长。`rim_price` 将 \(E_{ij}+G_{ij}\) 直接用作价格。低位行与新区间交长为零。若配对中的高位行有正交长，低位行贡献由 `low_partner` 控制在两高端的对数间距内，余量来自行平方积分与交长界。于是 \(2\sum_{j<i}G_{ij}\le S_i\)，无需按宽度二进分组。双重求和后，末端指示函数和的平方积分与总密度平方积分之和至多为 \(\sum c_i+2N\)。
3. 第二个价格为 \(E_{ij}+e_{ij}/2-h_i{\bf1}_{|y_i-y_j|\le2}\)。宽行令 \(e_{ij}=2\min(E_{ij},1-E_{ij})\)，窄行用反向偏差 \(D_{ji}\)。宽行低位贡献至多 \(h_i\)，另一方至多 \(1-h_i\)。窄行由 `dev_mid` 使每行贡献至多 \(1/2\)。价格可以为负，调用的费用不等式只需逐项上界。由此对所有后行，同时有 \(\sum_{j<i}D_{ji}\le S_i+2h_iQ_i\)。在宽行情形左边还可换成 \(2\sum_{j<i}\min(E_{ij},1-E_{ij})\)。这足够给出式 (7)(8) 的要求并控制每一行的未来偏差。

私有副本核对 218 个上游源及既有对象，Lean 4.37.1 单线程、信任级别零重编译和逐模块重放 13 份，检查 96 个具名证明、196 个常量，其中 137 个证明常量。公理限于 `propext`、`Classical.choice`、`Quot.sound`。记录摘要为 `7ddfa675c18d99e92b719427d749c855e0e716561aa19e38bb21a4981f121a9c`。

包外 `Independent.fees` 和 `Independent.current` 重述最后两项逐门不等式，后者直接由选定时刻的原始旧表、保留关系及实际 `Selection` 出发。严格编译及入口公理检查通过，私有文件 SHA-256 为 `28ed6a9d86d6e691a165f034db20a1b6bc16a5ee6d9251bb68b64c09bdd255f4`。
