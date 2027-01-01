# 换旗、奇尖点与驻定族双数矩阵的 Lean 核验范围

[OddFlags](./OddFlags/) 使用 Lean 4.37.1、固定 mathlib 版本，单线程、零信任重新编译本地模块。[审计记录](./OddFlags/AUDIT.txt) 列出源码摘要、逐声明公理及证明项的依赖路径。可用 [verify.py](./OddFlags/verify.py) 在相应环境重放。

* [OFGauge](./OddFlags/OFGauge.lean) 的 $\mathrm{two\_flags}$ 验证 [166](./166-nil-flags.md) 的换旗。给定带 Leibniz 法则的矩阵微分，验证 $\operatorname{Tr}(L(DP)P^{-1})$ 在两套旗上的相等性。明确输入包括共同分裂标架、常数换序、两个严格降旗条件、保持旗的换框微分及相同对角块。共同标架的几何选取保留手证。[OFSlots](./OddFlags/OFSlots.lean) 验证一个首槽及其余 Toeplitz 槽合出 $b=s+2$ 倍的一阶项。
* [OFCusp](./OddFlags/OFCusp.lean) 的 $\mathrm{stencil}$ 验证 [169](./169-higher-cusps.md) 的左、右和中间三种相邻二阶矩阵、两向乘积符号、端点交换子及迹。基环允许任意交换环。整链长度、幂零及无穷处粘合保留手证。
* [OFFrames](./OddFlags/OFFrames.lean) 的 $\mathrm{data}$ 在任意环验证 [172](./172-stationary-reader.md) 两列的双数标架、复合为零与 $-(Af+fB)$ 的首阶修正。[OFRead](./OddFlags/OFRead.lean) 的 $\mathrm{transfer}$ 对任意自然数次幂验证双数迹的换序，未交换算子系数。等式先在两个对角块的和上成立，随后可取普通迹。

共审计 47 条声明与 42 条实际证明依赖路径，公理均在三条标准公理内。六个本地模块重放通过，另经 leanchecker 全新重放审计入口。本机单进程执行记录的提交内存峰值 3318 MiB。上述程序不声称形式化相干层、参数下降、陈特征比较、各手证定理或一般有理霍奇猜想。
