# 共同输入下图任务的两种判定

对应[图上的最少共同输入](../ChargePackets/03-同一批七维因子上的精确覆盖与连通代价.md)。运行 `python verify.py`。使用 Lean 4.37.1 在临时目录独立重编，逐模块加 `--trust=0 -j1 -DwarningAsError=true`，审计 27 个命名声明和 13 条引用路径，5 个模块本地回放并运行 `leanchecker --fresh`。见 [AUDIT.txt](./AUDIT.txt)。

* [Path](./ChargePackets/Path.lean) 用任意整数势函数的端点差表示净次数，证明可作加法和取负时生成指定两点差恰好等价于连通。反向见证为连通分量的指示函数。
* [Raw](./ChargePackets/Raw.lean) 保留正负位置，两者只能相加。采用支持关系的放宽模型。每个非零正位置在同一块内须有某个非零负位置。即使只用这个必要条件，一条边的最低任务也必须由单块同时容纳两端；反向该块足以给出两点任务。
* [Common](./ChargePackets/Common.lean) 在同一份输入表上同时处理任意没有自环的任务关系。`ChargePackets.compare` 实际调用前两份证明，核对两种生成能力恰在连通但不共块的任务上分开。
* [Capacity](./ChargePackets/Capacity.lean) 核查每次附加至多 $L-1$ 个新点的计数界、达到全部中间规模及 $q^2$ 点时的算术特例。

没有在 Lean 中形式化阿贝尔簇、Hodge 代数、对称群表示、一般分拆任务算法或有限仿射平面的存在。
