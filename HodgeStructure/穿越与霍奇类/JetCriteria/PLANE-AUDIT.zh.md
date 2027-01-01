# PlaneProof　两张椭圆平面给出的保环对合

对应 [436](./436-rational-ring.zh.md)。从有顶次迹和零次增广的**可以非交换**的域上结合代数出发，证明反射确给代数自同构，并核对秩、交型、正次乘积及接回实际算子的方向。这里不预设目标反射乘法相容，乘法来自两份椭圆位置的消失公式。

* [PlaneData](./PlaneProof/PlaneData.lean) 用 Table 记录增广、顶次、积分和基准交型。Slot 是单张平面和伴随，假设与任意环元素的左、右乘积只剩标量倍数及顶次一项。对几何的奇数中次，这正是“与严格正次且低于中次的类相乘皆零”及 Poincaré 对偶的内容。已证伴随在积上满足增广导子恒等式，且任一图组合仍满足余下的乘法条件。
* [PlaneAction](./PlaneProof/PlaneAction.lean)、[PlaneRing](./PlaneProof/PlaneRing.lean) 给实际线性反射、二次作用、正负空间和真正的 AlgEquiv。已证明它固定任意两枚增广核内元素的乘积并保持顶次迹及交型。
* [PlaneRead](./PlaneProof/PlaneRead.lean) 从正交及两个交型比例计算图系数。Operations 用两个线性子空间表示已有曲线箭头和已有自对应，假设有对角、复合及箭头乘伴随的通常封闭性。若给定箭头实际，则在这些运算下反射实际当且仅当第二箭头实际。一律在显式非零分母和特征非二下计算。
* [PlaneMain](./PlaneProof/PlaneMain.lean) 核验秩与总入口 Plane.ring_reflection。在域上按普通线性组合计算，不含整格主张。

[脚本](./PlaneProof/verify.py) 使用 Lean 4.37.1、--trust=0、-j1、-DwarningAsError=true 临时目录重编，六模块二十四个定理的标准三公理白名单检查、统一入口到其余定理的二十三条证明项路径、逐模块回放及 leanchecker --fresh PlaneAudit 通过。[记录](./PlaneProof/AUDIT.txt) SHA-256 为 4967cdda6dd3ab857fccf91b7774daaaacdacb6d2470fa14adc9b19139e9d51e。

没有形式化光滑射影簇、实际循环、霍奇输入、正交子空间存在性、形变、辛图或一般猜想。上面所用的几何假设见 [437](./437-rational-two-planes.zh.md)、[438](./438-rational-cylinder.zh.md) 的手证。
