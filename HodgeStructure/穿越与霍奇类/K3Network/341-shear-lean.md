# Shear 的联合 Lean 入口

对应 [338](./338-shear-bridge.md) 的**显式定向、标记及一次块校正**。Lean 4.37.1，依赖锁见 [shear-replay.py](./shear-replay.py)。八模块以单线程、信任级别零、警告视作错误重编。[公理表](./ShearAudit.lean) 的十七份定理仅使用 propext、Classical.choice、Quot.sound 范围内的基础公理。从 [KSShear.assigned](./ShearUnion.lean) 到其余十六定理均有实际的[证明项路径](./SHEAR-PATHS.txt)。局部内核与 leanchecker --fresh 均通过，九份 SHA-256 已读回。以这次从头重跑的[整份日志](./SHEAR-REPLAY-VERIFIED.txt)为准。

入口在任意有限交换群 $B$ 上取平移坐标 $B^2$，输入每份需求一枚 $\Delta$，第一坐标非零。先于任何矩阵作以下选择。

* [模十二区分方向](./ShearTurn.lean)与[分段取号](./ShearSlots.lean)。整常数 $j,f,g$ 在该应用里分别是原剪切号、起点斜率下取整及上取整。每份需求在独占的十六枚指标中取一枚 $i$，$i+j=2c$，令 $i+j-g-f$ 模十二在一至四之间，反用不满足此条件。同时 $c\Delta_1\ne\Delta_2$。
* [仿射中点](./ShearLift.lean)的第二坐标按反射变号，两个标记同时取对，每个需求内中点映射 $b(y)$ 单射。[三染色](./ShearThree.lean)在整个群的平移置换上进行，每一色内起终点不重叠。
* 任选上述三色之一及任意含幺半环内的两批系数 $a_y,d_y$，沿本色的 $y\to b(y)\to y+\Delta$ 放入有向项。[逐项唯一性](./ShearPath.lean)给出[求和后的两个矩阵块](./ShearSquare.lean)。只有选择的有序对读到 $d_y a_y$，从中点标签出发经过本标签再回去的块逐项为零。矩形映射可先嵌入同一方阵环的相应角，系数乘法未用交换性。

这里对每份需求给出每一色单独使用时的结论；在 338 的应用里先把三色各占一份需求，重复差值。对同一差值可先任选第一份的染色，用 ShearSquare.correction 重新施于其余指标，因其只用起终点互斥。联合入口没有额外要求重复差值的染色自动相等。尚未形式化剪切正表的几何、框架实数构造、矩阵秩分解和以 Yoneda 箭头实现各层系数。
