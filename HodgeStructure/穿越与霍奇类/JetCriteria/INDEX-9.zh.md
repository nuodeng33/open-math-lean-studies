# 从真支撑到实际代数对应。两组曲面的任意混合积

**手证范围。** 以下给出两张 Polizzi–Rito–Roulleau 刚性曲面、一个高斯四曲线配置的十六个平方根所给曲面及其初等二群基变换之间的全部混合积有理霍奇猜想。两张刚性曲面还有共同的二重平展覆盖以及倒置二后的 Chow 动机同构。末尾精确对照 Commelin–Penegini 的问题 B。这些命题限于所列输入。一般有理霍奇猜想及问题 B 的一般范围尚未解决。

| 笔记 | 内容 |
|---|---|
| [84](./84-three-directions.zh.md) | 由一条阿贝尔纤维强制取回三维以内的行列式及全部有理霍奇张量 |
| [85](./85-surface-powers.zh.md) | 允许任意度、非伽罗瓦及异常纤维的曲面上实际投影 |
| [86](./86-rigid-powers.zh.md) | 两张 II 型刚性曲面各自的全部幂及从真支撑强制出现的四阶自同构 |
| [87](./87-gaussian-cover.zh.md) | 高斯四条椭圆曲线的显式双覆盖、分裂的负号除子及范数一环面分离 |
| [88](./88-sixteen-roots.zh.md) | 所有平方根里恰有八个发生域重合 |
| [89](./89-four-quotients.zh.md) | 通过二重等源和四个商取回真实 K3 对应 |
| [90](./90-mixed-products.zh.md) | 十六个根给出的曲面之间允许任意混合 |
| [91](./91-rigid-root-match.zh.md) | 不同轨道的两个根在共同等源上重合 |
| [92](./92-rigid-intertwiner.zh.md) | 二阶挠平移提升的反交换给出两张刚性曲面之间的非零对应及精确复合常数 |
| [93](./93-integral-pair.zh.md) | 共同二重平展覆盖与整 Chow 对应的八倍复合 |
| [94](./94-all-two-twists.zh.md) | 任意底上的初等二群平展拉回同时产生全部扭曲 |
| [95](./95-rigid-inversion.zh.md) | 公共覆盖允许单面不允许的反演提升，且它必交换两份全纯形式 |
| [96](./96-rigid-k3.zh.md) | 六阶商给出两张刚性曲面的同一张 K3 伙伴，解决跨组混合项 |
| [97](./97-question-b.zh.md) | 与问题 B 的对应、整格等距的有理代数化，以及其它允许的混合因子 |

先读[第 77–83 份](./INDEX-8.zh.md)可见第 84–87 份背后的支撑定理。第 89 份和第 95–96 份提供了独立的实际商构造。第 86、87、94 份中各自留出的跨项在后续步骤中得到处理。

## Lean 核验边界

[FibreProof](./FibreProof/AUDIT.txt) 以 Lean 4.37.1 单线程、零信任重编十个模块。三十二条定理均通过标准三公理审计，二十四条证明依赖路径、逐模块回放与总入口 fresh 回放通过。最高提交内存 3343 MiB。

* [FibreEuler](./FibreProof/FibreEuler.lean) 核对第 77 份相对移位、奇偶维数及欧拉数的算术步骤，以反常层的几何不等式及欧拉数一分类为输入。[FibreSum](./FibreProof/FibreSum.lean) 核对第 81 份交替映射非零时每个位置出现次数与底点和。
* [FibreGaussian](./FibreProof/FibreGaussian.lean) 在交换加法群、有平方为负一的算子及给定二元核时，证明第 88 份平方根的两种情形和两份限制恰一份分裂的群等式。[FibreReduction](./FibreProof/FibreReduction.lean) 核验第 89 份的分支奇偶计数和四个商的次数表。
* [FibreRoots](./FibreProof/FibreRoots.lean) 核对第 91 份商群上的两个符号角色在三阶旋转下重合、交集上不变符号必平凡。[FibreTrace](./FibreProof/FibreTrace.lean) 和 [FibreDeck](./FibreProof/FibreDeck.lean) 从八项迹、反交换及固定角色计算第 92 份两向复合均为三十二倍。
* [FibreKernel](./FibreProof/FibreKernel.lean) 和 [FibreIntegral](./FibreProof/FibreIntegral.lean) 从二重覆盖的图复合、共轭关系等加法群恒等式推出第 93 份两向整复合均为八倍。允许有挠加法群，全程无需约掉二。

没有形式化复代数几何、阿贝尔簇与线丛来源、霍奇模或 Chow 对应的外部定理。因此该核验覆盖所列局部推导。曲面、K3 伙伴及混合积结论仍为手证。
