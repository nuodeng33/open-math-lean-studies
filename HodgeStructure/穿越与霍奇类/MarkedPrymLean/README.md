# 标记覆盖的行列式次数与二平面旋转

对应[数学手证](../MarkedPrym/README.md)。在本目录运行 `python verify.py`。Lean 4.37.1 以 `--trust=0 -j1 -DwarningAsError=true` 在临时目录重新编译，4 个模块、28 个命名声明和 13 条证明项路径。限制公理至标准三项的子集，并使用 `leanchecker --fresh` 核验。[本次记录](./AUDIT.txt)和[引用路径检查器](./PATHS.txt)。

* [Threshold](./MarkedPrym/Threshold.lean) 对两个因子的正负体积计数证明约去相反项后的通式、可实现最短次数、任意预算的精确充要条件和初次的两个方向。其 `active` 是整数计数模型，余下的配对次数只用于下界。证明达到下界时取零份配对。
* [Dimensions](./MarkedPrym/Dimensions.lean) 将条件应用到 $u=7,v=3D+4$ 及同维的奇数 $D$。`MarkedPrym.same_dimension` 调用一般证明，得到两份十三维例子的阈值和余维二十六。另核查排列数例子。
* [Rotation](./MarkedPrym/Rotation.lean) 核查辛二平面上两种方向及相应剪切、块数估计、二点或三点求和和射影谱的标量判断。

这些是[第八份](../MarkedPrym/08-任意重复阈值之后一份循环生成全部混合幂.md)等手证中用到的组合及线性步骤。曲线、Galois 像、Hodge 型、实际代数循环、Schur 函子及从计数模型返回 Hodge 空间等未在 Lean 内形式化。
