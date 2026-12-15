# MF-25 · 2026-12-15 · 独立工作记录

起点为本分支 4d908023c1cc644ebc369ee607d8fe29eda88834。问题是实系数、同次数、系数欧氏逼近。已有 Lean 二择为 30 或 32。[J44AE](../J44AE/README.md) 的联合缺口检验和 [J44BO](../J44BO/README.md) 的同靶多线结论仍没有给出全局判定。

## 已审阅和重放

* 复看 BO 中方向度、满维水平线的一般性、有限参数与闭包的区分、平衡尺度及法向行列式。其一般实逃逸和四低槽有界性使用独立上游结论，并非附脚本穷举。
* 对 BO 的原脚本读后运行 `python -B J44BO/verify-same-boundary.py --cross`。所得两个非零行列式去掉公因子后在模 101 为 68、91，另有 36 组有理回读通过。脚本不核验度论、解集分片或上游全部赋值论证。
* [既有九次式](https://github.com/nuodeng33/open-math-lean-studies/blob/ebd7f53001554bc0566b20fc881f3adabeaf2797/MultiplicationBudget/degree32/synthesis/a-index-lines.md) 的相邻系数与 BO 中心相交。这里用独立的两个真实尺度直接构造完整靶上的逆邻域，不将有向数零解释为缺口。

## 待核实的新命题

1. 首一形式根的第九、十项同为零且参数正时，A 的完整实像闭包包含最后两槽不受限制的平面。
2. 典型的此类平面在完整实像闭包内部。先证每点有开邻域，再以[既有四槽外区定理](https://github.com/nuodeng33/open-math-lean-studies/blob/ebd7f53001554bc0566b20fc881f3adabeaf2797/MultiplicationBudget/degree32/synthesis/a-exterior.md)取得统一宽度。
3. 需进一步处理不与上述平面相交的候选缺口。没有通过邻域外推或数值试验宣布全覆盖。此线不改已有 Lean 文件。
