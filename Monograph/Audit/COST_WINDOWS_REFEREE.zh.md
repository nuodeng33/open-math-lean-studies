# 第五章独立数学审查　CostWindows

核对研究提交 `084c682fdabdd61b3dacb44b6bfecb195a22f322` 的 [SECOND-TERM.md §3 式 (9)](https://github.com/nuodeng33/open-math-lean-studies/blob/084c682fdabdd61b3dacb44b6bfecb195a22f322/MultiplicationBudget/general-degree/SECOND-TERM.md)，原件 SHA-256 为 `6773bcf8b9aa11b0f1253c1bab3fbb1e498c7ebbd0c055436cc5c97a586840ea`。冻结 8 源与 `check.py` 按文件名到 SHA-256 的排序紧凑 JSON 摘要为 `8148c2628c75d2256d635d2640307a5e8a6dc41be62c757efcd6effd201ce413`。

**结论**　两切口局部化及具体的合格窗口充分条件通过第三关。范围包括式 (9) 所用的局部预算和恢复原始费用。尚需由实际调度给出切口、阈值和足额位置的条件，本包独立使用时不能据此推出整个第二项定理。

`amount` 是 \(\sum_{i\in Y}(c_i+2-2K)+K^2|A|\)。`Supports` 要求可测、有限测度及逐行非零位置包含于集合。对研究原稿的有限闭区间并集，`cover_support` 已直接验证这些条件。`expanded` 通过平方展开得到与总残差相等的恒等式。截取子族时 `part` 保留完整旧枢轴和费用，不能把已跳过的旧行从费用计算中抹掉。

若切口时第 \(d\) 大正枢轴为 \(m\)，严格大于 \(m\) 的旧枢轴少于 \(d\)，不小于 \(m\) 的至少 \(d\) 个。`barrier_of_rank` 用已出现的所选枢轴互异及后续旧集保留切口行，验证 `Barrier` 的计数条件。还需各后续所选行费用严格小于 \(d\)。这一步把 \(m\le a\) 与 \(m\le z-a\) 都推出，所以 \(z>2a\) 的长提升也可用统一的支集下界。

`middle` 删除两切口前各自超界的例外行，总计至多 \(2d\) 个，剩余时间窗口的密度支集在 \(B=A\cap(\log_2m,\log_2n]\) 中。其余保留行在 \(B\) 外。半开端点约定允许两个阈值相等。对被删行只需付每行至多 \(2K\) 的局部预算损失。由互补子族非负和 `restore` 的费用单调恢复，得到
\[
 \mathcal R(Y,B;c)\le\mathcal R(I,A;\ell)+4Kd+\sum_{i\in I}(c_i-\ell_i).
\]
当 \(d=O(K)\) 且全局两项按原文分别为 \(QK^2,RK^2\) 时即为式 (9)。

`qualified` 对 \(0<\theta\le2\) 选取门槛 \((\theta/3616)^4\)。原稿区间的均匀质量为 \(\theta/4\)，区间误差至多 \(\theta/16\)，剩余行比例至少 \(3/4\)，故候选数至少 \(9\theta|W|/64\ge\theta|W|/8\)。空窗口单独处理，非空时证明中间子族非空后才归一化。

私有副本核对 255 个上游源及既有对象。Lean 4.37.1 单线程、信任级别零重编译和逐模块重放通过。检查 25 个具名证明和 72 个常量，其中证明常量 49 个，公理限于 `propext`、`Classical.choice`、`Quot.sound`。记录摘要 `45baa1940ac3a95c5b38e984e6b183de30de48c0a671d78f02072d9f43cae47f`。包外 `Independent.localized` 直接以两个实际切口的秩计数、先前包含与后续保留为前提，对闭支集并集重述展开后的不等式，严格编译及入口公理检查通过。重述 SHA-256 为 `2c279673cd9c0d837b04e74f71c91b0f998e6bb74c5b0c7775113f68812268ba`。
