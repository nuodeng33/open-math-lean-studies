# 逐层改变收缩顺序的精确代价

Lean 4.37.1。此包只形式化有序 Chow 模滤过论证中的组合选择步骤。令 $m>0$ 为槽数，$b>0$ 为轮次。每轮把 $1,\ldots,m$ 排列贴在各槽，随后任取一槽并把该槽所贴的数加到它的总数。预算同时限制所有槽的最终总数。

* FilterOrder.Can 是允许后续排列依赖此前所选槽和现有总数的递归量词。FilterOrder.optimal 证明这种方式所需最小预算为 $m+b-1$。使用 $b=k+1$ 的编号，重排由 move 和 renew 给出。
* FilterOrder.Static 只问预先固定的一串排列能否控制重复选择同一槽的所有路径。每槽所得数非负，故其它路径在该槽的代价不能超过重复此槽的路径。static_lower 检验下界 $2B\ge b(m+1)$。strict_gap 证明在 $m\ge2,b\ge3$ 时固定排列无法达到逐步重排的预算。手证给固定顺序的相应匹配上界，未将这个上界列作此包的形式化结论。
* FilterAudit 审计本地声明。PATHS.txt 从 strict_gap 实际证明项检查 13 条依赖路径。复核命令为 `python verify.py --packages <Lean 工程的 .lake/packages 目录>`，依赖须事先编译。脚本在独立临时目录重建本地模块，审计并进行内核回放。

这个包不形式化代数几何、表示、Tor 或霍奇猜想。
