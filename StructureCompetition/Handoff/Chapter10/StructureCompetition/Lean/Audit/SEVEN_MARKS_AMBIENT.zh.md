# 第十章全秩标记的统一上界与解析延拓

对照 `MultiplicationBudget/general-degree/SEVEN-MARK-MAX.md` 第 1、3 节与 `SEVEN-MARK-BOUND-CHECK.md` 第 1、2 节。研究提交为 `9cb4492429ef0e7cd4545874d4c7b2ac36c991f2`。主要入口为 `StructureCompetition.SevenMarks.Ordered` 和 `StructureCompetition.SevenMarks.Ambient`。

## 固定弱点的全秩上界

`Data.programMap` 是真实首一中心化目标的 43 个普通系数。源坐标由 33 个背景参数与两组各 5 项的标记组成。两组分别采用有限图或倒数图，在不同位置上解出常数行和一次行，再代入首尾两因子和最终读出。`Data.chart_real` 从该坐标值直接构造真七门程序。

`Data.full` 要求这张方图在相应原像上确实有单射微分。`Data.ordered_full_iff` 证明有限位置换臂相当于可逆的线性换图。`Data.full.usable` 把任一竖直核方向提升成程序源方向，其输出微分为零，故全秩迫使两点各自的竖直核为零。

于是 `Data.full_bounds` 在 h 非零下同时给出有限实际位置、有限标记各至多七个。即使全部位置或标记无限，能与某个伙伴构成全秩表示的标记总数仍至多七个，不同无序对至多二十一个。这只限制同一弱点，伙伴可以变化。

## 实解析局部截面

`Data.analytic` 从多项式各行的解析性和全卷积出发，证明位置分离处整个程序图解析。`Data.full.localSection` 用解析逆函数定理，在中心化目标附近选取解析源坐标，保持位置分离和 h 非零。`Data.centered` 证明实际输出的四十三次项为零。通过平移和非零最高项缩放，`Data.full.ambientSection` 将截面提升到全部 45 个系数的欧氏邻域。每个该邻域内的 44 次多项式都由平移和缩放后的真七门程序得到。

`simultaneous` 对给定的任意有限全秩标记对族取共同开邻域，每一支都通过原先指定的中心原像。本结论要求逐对满秩。两个有理样例的[二十一个竖直候选对](SEVEN_MARKS_SHARP.zh.md)还需全秩证书才能无条件套用此定理。这里没有计数目标空间中的腔室。

## 复核

Windows Lean 4.37.1，59 个模块严格编译，按精确模块名分批通过内核重放。逐项核对 669 个声明的 `#print axioms`，其中 260 项具名证明，仅见三个标准公理的子集。模块名到 LF 源码 SHA-256 的排序紧凑 JSON 摘要为 `406561a2d41d471686a86a4d689086c7441b24258d05bfd5d456f3564bd6f0cb`，私有逐声明记录摘要为 `8431544722cd3819e15d38c1c517d861fd80be22e48e6d1cd22cdec9afcdd828`。
