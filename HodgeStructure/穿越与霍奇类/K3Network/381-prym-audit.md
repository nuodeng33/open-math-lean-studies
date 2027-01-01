# Prym 的五个 Lean 入口及本次核验边界

沿 372–375、378。以下是这些手证中若干可独立读取的代数步骤。几何来源和使用它们所需的群与上同调论证仍按各页手证。

* [KSPrym.sizes 与 narrow](./PrymSigns.lean)。从 [PrymTables](./PrymTables.lean) 中的整数表出发，乘积指数相加、重数相乘，按相同指数合并。前者给 372 (1) 的五个非零指数重数。后者说明若一份非负整数表同时逐项小于等于两个端同态表，它只能在零处有系数，且该系数至多二。没有把 362 的两端几何或表的张量解释放进这一证明。
* [KSPrym.full_turn](./PrymDyn.lean)。在任一交换环的模上，将 373 成对共轭先按 [PrymTurn](./PrymTurn.lean) 的两行原式定义。对 $N^2=0$，第二个输入在 $N$ 的像内时，共轭既保两圈合成的余圈值，改变量又在 $(-\theta w,w)$ 中，且每个这样的方向按 $\theta$ 变换。它没有形式化基本群、抛物上同调商或两次碰撞独立性。
* [KSPrym.both_zero](./PrymThree.lean)。取有限维域上线性空间 $V$，双线性型左非退化，维数至少五，$U+W=V$。把 375 最后一节两图的系数分别延成全空间的线性泛函，输入两份由括号得到的包含关系与标量等式，系数常数可任意。则两泛函在各自原子空间上全为零。[PrymKernel](./PrymKernel.lean) 从非零值推出单向的余一维生成。[PrymSkew](./PrymSkew.lean) 把另一子空间上的两张泛函和对那一枚额外生成元的配对合并为三坐标单射，[PrymRank](./PrymRank.lean) 给总维上界四。并未在这里形式化李代数的括号推导或其它阶数的分支。
* [KSPrym.first_pair](./PrymCharge.lean)。从 378 的两个同余与圆权平衡式推出任一不平衡输入的最少位置数 $62$ 与 $32$，在总数九十四时恰有两种共轭形式。没有把其中任一输入实现为代数循环。

[重放脚本](./prym-replay.py) 使用 Lean 4.37.1。十个模块以单线程、信任级别零重编，警告视为错误。[公理表](./PrymAudit.lean) 列二十二项定理，依赖只在 propext、Classical.choice、Quot.sound 内。[证明项观察](./PRYM-PATHS.txt) 核对由五个入口到其余十七项的实际路径。局部与独立 leanchecker --fresh 均已通过，[整包日志](./PRYM-VERIFIED.txt) 的十一项哈希已读回核实。
