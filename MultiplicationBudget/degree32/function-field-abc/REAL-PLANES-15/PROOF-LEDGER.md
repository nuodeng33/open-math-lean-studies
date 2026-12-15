# MF-25 证明账本　2026-12-15

起点为 `research/mf25-function-field-abc` 的 `4d908023c1cc644ebc369ee607d8fe29eda88834`。
这里只处理[实系数、同次数、欧氏闭包](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/matrix-functions-and-stability/MF-25/README.md)。[既有形式化](../../../README.md)仍给 $d(6)\in\{30,32\}$。本轮没有判定是哪一个数。

## 本轮证明

* [中心平面](README.md)及[独立审计和加强](AUDIT.md)承接 [J44BP](../J44BP/PROOF-LEDGER.md) 的待检验命题。一般的开带和无主元的闭包结论见既有 [a-real-strip](https://github.com/nuodeng33/open-math-lean-studies/blob/ebd7f53001554bc0566b20fc881f3adabeaf2797/MultiplicationBudget/degree32/synthesis/a-real-strip.md)、[a-wall-ratio](https://github.com/nuodeng33/open-math-lean-studies/blob/ebd7f53001554bc0566b20fc881f3adabeaf2797/MultiplicationBudget/degree32/synthesis/a-wall-ratio.md)。本轮把一般性放在 23 个高槽上，同时处理全部中心，换掉退化主元。对每个一般冻结，整族中心平面与 A 闭包边界合计至多 93 个交点。
* [带标直线](RIDGES.md)把一个假想联合缺口变成必有非零有向扫线次数的二维链，计入同一底点上的多个标签以及低维底上可能出现的环。
* [纤维维数](FIBERS.md)用核向量场和加权平面证明三图在一般冻结下所有有限参数纤维至多一维，且只有有限个四低槽目标可能有一维纤维。C 的三个有限八次反射面在同一冻结的所有靶上也只有有限纤维。审计发现 §6 的 w、V 在第四反射图可为三次，已校正，输出总次数仍至多六。

## 复算与断点

在本目录用带有 SymPy 和 python-flint 的 Python 及 PowerShell 7 运行以下核查。

~~~text
python -B verify-angles.py
python -B verify-reflections.py
python -B ../J44BP/verify-plane.py --cross
pwsh -NoProfile -File ./verify-fiber.ps1 -Python python -Threads 4
~~~

本轮重跑均成功。角公式和换主元核验通过，三张反射图的末矩阵秩均为 3，另有 33 组有理微分及 33 组门计算。四项限制秩均为 24。模 998244353 的两结式公因式次数依 A、B、C 为 3330、0、32。见[复算输出](replay.txt)。这些是有限域和有理数核验，平面横截、交重、维数、拓扑和邻域推导见各篇经典证明。

独立重建起点中与二择定理相关的 60 个项目模块，使用 Lean 4.24.0 和已有的依赖缓存。`dSix_eq_thirty_or_thirty_two` 与 `dSix_eq_thirty_two_iff` 的公理打印仅列 `propext, Classical.choice, Quot.sound`。旧模块未覆盖本轮证明。

下一步须判定二维底上不同标签在同一目标的换标，以及仅由 A、B 非固有端在低维底上给出的二维链，能否具有上述扫线次数。若存在共同开缺口则 $d(6)=30$，若排除所有共同开缺口则 $d(6)=32$。上面的交点上界没有排除远离中心族的缺口。
