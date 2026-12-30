# 有分歧整格和配对约束的代数核验

对应[数学手证](../TwistFiltration/README.md)。用 Lean 4.37.1 运行 `python verify.py`，在临时目录以 `--trust=0 -j1 -DwarningAsError=true` 逐模块重编。共 5 个模块，27 个命名声明的公理上界为标准三项，10 条证明项路径，本地模块回放和 `leanchecker --fresh`。详见 [AUDIT.txt](./AUDIT.txt)。

* [LocalTwist](./TwistFiltration/LocalTwist.lean) 核验交叉同态的二点公式、主方向消去、共同因子、平方关系及手柄坐标的两份整除。
* [Shear](./TwistFiltration/Shear.lean) 核验剪切差、全支撑与两点支撑的共同核，以及由非零泛函取回像向量。
* [Total](./TwistFiltration/Total.lean) 在秩一作用公式、差值取值、归一化和线性假设下，证明全部像线上的特征值相同。另用张成假设推出全空间标量性。允许特征二。
* [Separation](./TwistFiltration/Separation.lean) 核验仿射校正、二进第二层平方式、独立复共轭后的型差和由对偶抽取系数的代数性传递。

这些是代数步骤。惯性比较、有限 étale 选点、连通群及 Abel–Fermat 的实际对应仍在数学手证中。
