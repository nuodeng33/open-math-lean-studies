# 第五章独立数学审查　SharpLimits

对照研究提交 `084c682fdabdd61b3dacb44b6bfecb195a22f322` 的 [PROB-PACK.md §6](https://github.com/nuodeng33/open-math-lean-studies/blob/084c682fdabdd61b3dacb44b6bfecb195a22f322/MultiplicationBudget/general-degree/PROB-PACK.md)，原件 SHA-256 为 `1d7d10c4a60422fd9f09352e660a5304034136df9673c25d467fdb809177131b`。15 份 Lean 源与 `check.py` 的文件名到 SHA-256 映射经排序紧凑 JSON 求摘要为 `0164a3abedb54609be670867b532765bc37888e9df702abbdab9170520464ccf`。

**结论**　精确首项及有理阻碍的第三关通过。首项常数为一。代数边界和实边界的归一化亏损各自趋于一，二者之差的相同归一化趋于零。这里没有推断 \(D(m)=d(m)\)，也没有据此确定第二项。

## 原模型与量词

`identity` 先任取实数 \(c<1\)，再对所有充分大的自然数 \(m\)，同时对所有满足
\[
 r\ge m^2-cm^2/\log_2m
\]
的自然数 \(r\)，给出 \(r+1\) 个变量上的非零有理多项式。它消去所有预算至多 \(m\) 的实权、恰好 \(r\) 次的系数向量。`exactOutputs` 要求最后一项非零，`RationalChart.outputs` 展开为对 \(n\le m\) 和 `Computes (inputs ℝ) n p` 的存在量词，加最终次数与各系数相等。未对中间多项式次数、相消、单个实纤维的秩作额外限制。对每个固定 \(m,r\)，恒等式在选取具体程序之前固定。`not_dense` 通过同次欧氏稠密性蕴含无有理恒等式，给相同范围的不稠密结论。

## 对有限方案的数值复核

- `Packing.Scale.regime` 先以 \(\max(c,0)\) 处理非正常数，取固定 \(h\ge12\) 使 \(\max(c,0)h+10<h\)。`initial_depth` 取固定 \(j>0\) 满足 \(256\,\mathrm{budget}(h)\le2^j\)，再定 \(R\ge8\) 使初始比较损失可控。所有这些选择都在阈值预算和次数之前。
- 令 \(t=\mathrm{cycles}(m,h)\)，\(q=\lfloor\log_2\lfloor t/128\rfloor\rfloor\)。对充分大的 \(t\)，有 \(128\,2^q\le t<256\,2^q\)，从而 \(2^{j+q}\) 足够达到四分树的卷积深度。令 \(K=32h\cdot512R^j\)，\(z=\lfloor m/(K4^q)\rfloor\)，\(a=3^qz\)。`sufficient_seed` 由固定常数乘 \(t^3\) 最终小于 \(2^t\) 保证 \(z\) 为正并承担碰撞矩估计，避免出现零宽方案。
- `initial_block` 与 `ordinary_block` 先按因子 \(R\) 缩小，再逐层从 \(4n\) 缩至 \(3n\)。末尾三层宽依次为 \(512a,32a,2a\)。原稿的等宽步骤在此被几何缩减取代。费用和最后所需集合大小同时可行，关键余量分别由 \(6^q/4^q\) 与 \(9^q/8^q\) 增长给出。后一个严格界保证 \((\mathrm{totalCost}(m)-r)(1+3(H+1))<a^2\)，\(H=4h\)。在使用自然数减法前，已从无恒等式假设推出 \(r\le\mathrm{totalCost}(m)\)。
- `Resources.valid` 的末层比较系数上限为 \(2^t\)，原子上界为 \(1/(m^2 2^{12ht})\)，固定位置罚因子为 \(2^{5h^2t}\)。`mass_low` 和 `mass_diff` 分别验证四个及八个位置全部固定的代价。`mass_first` 与 `mass_last` 对两种坏事件各给 \(1/4\) 的上界，足以取得严格小于一的合并上界。随后调用 `Pools.blocked`，没有留下外加的可行方案假设。

## 极限与独立复现

`sharp_deficit` 取达到代数边界的 \(D(m)\)，由上面统一于 \(r\) 的结果给下界。另一侧复用 `Variations.measured_upper` 到 `TaperedConstruction.relative_leading` 的实构造。于是对任何逐点夹在 \(d\) 与 \(D\) 间的自然数列 \(b\)，
\[
 (m^2-b(m))\log_2 m/m^2\longrightarrow1.
\]
`real_limit` 中的 \(\Delta(m)=m^2-d(m)\) 在实数中相减。`algebraic_limit` 对 \(D\) 得同一首项。`gap_limit`、`gap_small` 处理 \(g(m)=D(m)-d(m)\)，利用 \(d(m)\le D(m)\) 消除自然数截断，得到 \(g=o(m^2/\log_2m)\)。

私有复本核对 246 个上游源与既有对象，Lean 4.37.1 单线程、信任级别零重编译本包并逐模块重放。15 份模块含 59 个具名证明、168 个常量，其中证明常量 139 个。公理全集限于 `propext`、`Classical.choice`、`Quot.sound`。复核记录摘要 `ef811a2d130d30c579a14e3ee7dc13d3f1616a764b77c2fedfd8cbe898cf8e22`。

另外从包外严格编译 `Independent.every_program` 和 `Independent.both`。前者直接量化任意乘法次数不超过预算的实程序及其非零多项式，后者直接使用 `Real.logb 2` 和实数中的 \(D(m)-d(m)\)，核对上述三个极限。两个入口公理检查通过。私有重述摘要 `ae2b9dece2560b97ac84a99ba0b49d4296b28277a4f0d80c273f2e6c87e90ca1`。
