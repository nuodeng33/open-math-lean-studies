# 绝对微分读回和极化相似的算术核验

这是 Lean 4.37.1 的独立算术核验。它与 jets-X、XI、XVI、XVII 的手证对应。

* HybridBlocks、HybridDegree 的终点 HybridPolarization.both 使用 Mathlib 的四平方和定理，对每个自然数 d、每个块数 r 同时构造 4r 阶整矩阵和二阶高斯整矩阵。分别验转置乘积和共轭转置乘积为 d 倍单位阵，行列式为 d^(2r) 和 d，两者乘积为 d^(2r+1)。所用高斯整数为 Zsqrtd (-1)。
* HybridBoundary 中 CompactBoundary.pushforward_input 与 CompactBoundary.boundary 在任一交换环中推导完整几何级数、按两端实际截去的短和，以及它与除子类乘积的消失。已给出的幂消失是输入，几何上的紧支撑代表仍需单独证明。
* HybridCounts 中 CompactBoundary.few 证明每个 p≥2 的分块选择同时满足两个单项式预算和两个求值秩亏余维的数值要求。CompactBoundary.stamp_indices 核验不等双次数在紧支撑测试中出现的维数和次数。未把层上同调消失、导出换底和奇点集的几何维数论证并入这份算术检查。

复核命令为

    python -B verify.py --packages PATH

PATH 指固定提交的 Lake 依赖目录。程序在临时目录由五个源码重新编译，启用 --trust=0、-j1 和警告转错。审计入口列出十九条声明，另外检查十五条指定的真实证明项依赖路径。允许的公理至多为 propext、Classical.choice 和 Quot.sound。逐模块和 --fresh 内核回放结果以 AUDIT.txt 为准。PATHS.txt 是另行运行的只读观察程序，证明不导入观察程序。

这里没有形式化 Hodge 理论、紧支撑构造、阿贝尔簇和向量丛的几何论证，也没有完成一般有理霍奇猜想。
