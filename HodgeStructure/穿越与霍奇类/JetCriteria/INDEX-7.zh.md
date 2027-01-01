# 一个有限素地上的原函数次数与不同位置的选择

本组为手证。若给定余维 $p$ 的有理霍奇类，在固定好仿射开片上模 $\ell^m$ 的整原函数能在无界精度上做到次数 $o(\ell^{m/p})$，则该类在此开片上为零。只需一个好素地，不需要输入本身的弗罗贝尼乌斯不变性。尚未证明每个有理霍奇输入都存在这种开片和这种改进。

| 笔记 | 内容 |
|---|---|
| [68](./68-frobenius-control.zh.md) | 反向提取与弱完成格的混合特征次数收缩 |
| [69](./69-adaptive-primitive.zh.md) | 截断精度保留额外微分整除，避免损失一个精度因子 |
| [70](./70-slope-cost.zh.md) | 最大斜率给出的真实最优次数指数与实际原函数 |
| [71](./71-one-place.zh.md) | 对任意有理霍奇类以自配对得到临界指数 |
| [72](./72-moving-primes.zh.md) | 容许特征零中的极点移动，仅固定剩余开片 |
| [73](./73-rational-quadric.zh.md) | 二次曲面乘积上的有理类达到界，改变一份除子后成本骤降 |
| [74](./74-separated-slopes.zh.md) | 多项费用加总时，每张斜率表须由某一个结构覆盖 |
| [75](./75-two-places.zh.md) | 极一般双平面 K3 二十一次积在两个素地的结构竞争差异 |
| [76](./76-twenty-one.zh.md) | 全部 20 份可增长位置数对应的最小方案数及[检验](./check_slots.py) |

**Lean 边界。** [SlopeProof](./SlopeProof/AUDIT.txt) 随附 8 个模块、20 条定理、15 条依赖路径。以 Lean 4.37.1 单线程、零信任重编本地源码，审计标准三公理，逐模块回放及总入口 fresh 回放均通过。其 [SlopePhase](./SlopeProof/SlopePhase.lean)、[SlopeTrace](./SlopeProof/SlopeTrace.lean)、[SlopeNorm](./SlopeProof/SlopeNorm.lean)、[SlopeCycle](./SlopeProof/SlopeCycle.lean) 对应[第 62–67 份](./INDEX-6.zh.md)中的有限相位和、傅里叶分离、共轭乘积不等式与互补次数下界，不含几何单值或晶体计算。[SlopeStep](./SlopeProof/SlopeStep.lean) 和 [SlopePack](./SlopeProof/SlopePack.lean) 核验第 69–70 份的递归每条分支的次数、系数和微分误差、末端合并及指数吸收。[SlopePair](./SlopeProof/SlopePair.lean) 在非零自配对的抽象集合上，以一次收缩、归一化赋值和小球下界为输入，推导指数不等式。外部几何、混合特征理论及多槽结论仍是手证。
