# RootGate 四个 Lean 入口的边界

沿 [345](./345-kernel-square.md)–[348](./348-root-double.md)。用 Lean 4.37.1 对二次反射和分裂操作中的**代数计算**作内核核验。依赖锁和重放入口见 [rootgate-replay.py](./rootgate-replay.py)，[审计表](./RootGateAudit.lean)、[证明项路径](./ROOTGATE-PATHS.txt)及[整包记录](./ROOTGATE-VERIFIED.txt)。八个模块以单线程、信任级别零并将警告视为错误重编，十七个定理只依赖 propext、Classical.choice、Quot.sound 中的基础公理。四入口至其余十三份证明均有路径，逐模块和 leanchecker --fresh 全部通过，九个哈希已读回核对。

* [KSRootGate.reflected](./RootGateFull.lean) 在任意域上的非交换代数内，先用[两分量测试](./RootGateTest.lean)确定归一因子，再用[分块复合](./RootGateBlock.lean)和[反射换元](./RootGateRoot.lean)计算整张平方，包括两处真实混合项归零。输入包括旧平方、输入侧平方、自然性、球面测试的读数、输入输出的作用差，以及 346 由几何给出的根标定。这些输入都在声明中列为假设。没有把上同调或核的存在写成默认公理。
* [KSRootGate.retag](./RootGateTwist.lean) 用旧校正与待反射曲线的交数、曲线自交及 $\beta$ 与曲线交数为一，更新整线改标，并检查使严格变换、输入侧和输出侧同时给出所需次数的例外系数唯一。
* [KSRootGate.split_layer](./RootGateSplit.lean) 在任意交换环的模上给出一次平方根换底后的分裂商。源 $U$、中间 $M$、末端 $V$ 给在 $M$ 正合且末箭头满的两段。对 $U\oplus M$ 上的算子 $(u,m)\mapsto(0,i(u))$，平方为零，除去像实际同构于 $U\oplus V$。对应 343 与 348 的模二层计算。
* [KSRootGate.folded](./RootGateLower.lean) 核验 348 末段从三层向一次环境取回的模计算。这里 $M$ 已经取指定子模的逆像，核为 $i(U\oplus V)$，顶商是 $U$。模掉 $i(0\oplus V)$ 后，原参量的动作是顶到底的 $U$，其平方为零且像与核相同。表述用代表元同余，未在 Lean 中直接使用层平坦性判据。

上述证书未形式化导出范畴、平坦层族、K3 周期、解析翻转或全部几何存在性。341 和本包在不同处核算一次矩阵。341 确认特定支撑之间的校正项，本包确认反射已知解时的全部混合积恒等式。
