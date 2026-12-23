# 第五章独立数学审查　CostTransport

核对研究版本 `084c682fdabdd61b3dacb44b6bfecb195a22f322` 的 [COST-STABILITY.md §4 与总定理](https://github.com/nuodeng33/open-math-lean-studies/blob/084c682fdabdd61b3dacb44b6bfecb195a22f322/MultiplicationBudget/general-degree/COST-STABILITY.md)，原件 SHA-256 为 `8d5e67e854285f30107ada2832ae5d915e541b8912afba5e3f17493a9d151558`。冻结的 14 源与 `check.py` 按文件名到 SHA-256 的排序紧凑 JSON 摘要为 `22bbdcd78cb6d878fdaef88e058d64c3b3c69e470e993d3fc16691594ae21ae8`。

**结论**　实概率测度、一阶 Wasserstein 上界及任意区间的统一偏差界通过第三关。全部区间使用同一耦合。前提沿用 `CostFlatness.Test`，有 \(N>0,K\ge1,0<\sigma\le1\) 与有限方差，允许任意支集间隙和任意重复费用。

对每一行和实位置 \(t\)，取长度 \(2\rho_i(t)/F(t)\) 的半开区间，左端为所有更早行的长度之和。按时间顺序，`partition` 证明在 \(F(t)>0\) 时各区间拼成 \((0,2]\)，零长度区间为空。以 \(F(t)/2\) 乘该区间指标作为平面密度，沿第二坐标积分给 \(\rho_i(t)\)，而沿各行求和得到 \(F(t)/2\) 乘 \((0,2]\) 指标。在 \(F(t)=0\) 时，每项都为零，故除法在零处的取值不影响证明。

`sheet` 真正在 Lebesgue 乘积测度上加权，`column` 再把第一坐标送往 \(c_i/K\)。`plan` 将各列按 \(1/N\) 合并。`first` 与 `second` 验证两个推前测度。实际经验分布在同一费用处累加重复的 Dirac 质量。第二边缘为 \((0,2]\) 上一半的 Lebesgue 测度，与闭区间均匀律相同。`Coupling` 检查总质量、两边缘与绝对距离可积性。`wassersteinOne` 取所有有限一阶代价耦合的积分下确界。这里有显式可行耦合，排除了取空集下确界的问题。上游时间偏差给 \(3181\sqrt\sigma\)，行内插值与总密度偏差再给 \(6\sqrt\sigma\)，故总界为 \(3187\sqrt\sigma\)。

`cut_bound` 对任意向下封闭集分别估计阈值附近的均匀质量和跨越阈值所需的距离，未假设经验测度没有原子。`cuts` 将任一 `OrdConnected` 集表示成两个嵌套下集之差，包括开、闭、半开区间和退化情形。取 \(v=\sigma^{1/4}>0,\ \delta=56v\)。单端误差至多 \(56v+(3187/56)v\le113v\)，两端合为 \(226v\)。

私有副本核对 242 个上游源及既有对象，Lean 4.37.1 单线程、信任级别零重编译与逐模块重放 14 份，检查 61 个具名证明和 125 个常量，其中证明常量 101 个。公理限于 `propext`、`Classical.choice`、`Quot.sound`。记录摘要 `4b52b37c496f42ca5659445f450994f004d7fc49ec185e780a109fa555558f04`。

包外 `Independent.laws` 进一步对任意满足上述条件且 \(\sigma_n\to0\) 的序列证明 Wasserstein 距离趋于零，并对每个固定 \(0<\delta<2\)，证明归一化费用落在 \((2-\delta,2-\delta/2)\) 的频率趋于 \(\delta/4\)。严格编译和入口公理检查通过。私有文件 SHA-256 为 `4d69800ac813bc4b60f24ac08f0a49a41ae43ae70de5279a4aa5c090f138a433`。
