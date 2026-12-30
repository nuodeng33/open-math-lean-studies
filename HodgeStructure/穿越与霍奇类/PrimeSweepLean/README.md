# 共轭标记、局部积分和惯性权

对应[数学手证](../PrimeSweep/README.md)。用 Lean 4.37.1 运行 `python verify.py`，在临时目录逐模块以 `--trust=0 -j1 -DwarningAsError=true` 重编。5 个模块，21 个命名声明的公理上界为标准三项，9 条证明项路径，本地模块回放及 `leanchecker --fresh`。见 [AUDIT.txt](./AUDIT.txt)。

* [Orbit](./PrimeSweep/Orbit.lean) 核验换位后的平移差，在给定单一相位作用时取出每个提升的零值。
* [Disks](./PrimeSweep/Disks.lean) 从 $l^e$ 整除 $k$、$k\ge2$ 和 $l\ge3$ 推出 $k-e\ge2$，处理整数首项及典范次数与提升后相遇数的不等式。
* [Inertia](./PrimeSweep/Inertia.lean) 在给定驯权区间及非平凡循环的指数距离条件下推出矛盾，另核验一般非交换环中的剪切幂公式。
* [Shear](./PrimeSweep/Shear.lean) 核验两种相位消掉同一行、旧相位消掉剩余列及旧平移的精确校正恒等式。

这些有限代数结论不包括线性系、惯性、形式积分、阿贝尔簇剩余像或 Hodge 猜想本身的形式化。
