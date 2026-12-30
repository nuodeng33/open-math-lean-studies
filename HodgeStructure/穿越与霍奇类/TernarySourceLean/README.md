# 一条三点曲线因子的组合恢复

配读[数域内的四点覆盖](../TernarySource/README.md)。进入此目录后用 Python 3 执行 `python verify.py`。使用 Lean 4.37.1、自带的 Init 和本地文件，核验包含 `--trust=0` 重编、逐项公理核对、证明项依赖路径、局部模块 leanchecker 回放以及入口的 fresh 回放。[运行记录](./AUDIT.txt)含 36 个声明、18 条证明路径，全部通过。

* [Inversion](./OneFactor/Inversion.lean) 在任意域上证明有限和交换与幂函数反演。主项 `OneFactor.no_denominator` 的输入是互异的 $n$ 次单位根列表，在乘二下封闭，$n$ 在域内非零，特征非二、三。对取值在 $0,1,-1$ 的非零表，除一次外的所有逆幂矩不可能同时为零。见[第一份第三节](../TernarySource/01-局部总有未分歧处就能控制整投影.md)。
* [Ternary](./OneFactor/Ternary.lean) 证明首末位旋转、居中剩余的三进位以及单个位置的符号恒等式。输入含整数相等的两份居中表示。任意带号位的大小界及非零性见[前一包](../KummerPairs29Lean/BranchMoment/Digits.lean)。
* [Global](./OneFactor/Global.lean) 证明 `OneFactor.one_factor`。把标号先乘入同一倍率，互补位置按负号、相邻位置按剩余和上下界，以三进表示决定两列的差。在此输入下，整列之一必恰为指定三点型或其反向。输出的列选择和符号必须对每个位置同时成立。手证对应[第二份](../TernarySource/02-三进条件确定一条雅可比和直线.md)。

覆盖、复乘互反律、分歧指数、型的几何来源、幂等元及代数对应均在配套数学手证中。本包没有把它们作为已在 Lean 中构造出的对象。
