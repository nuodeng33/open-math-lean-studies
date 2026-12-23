# 第五章独立数学审查　ProjectiveSections

对照研究提交 `084c682fdabdd61b3dacb44b6bfecb195a22f322` 的 [LOCAL-FLAG.md](https://github.com/nuodeng33/open-math-lean-studies/blob/084c682fdabdd61b3dacb44b6bfecb195a22f322/MultiplicationBudget/general-degree/LOCAL-FLAG.md) 首步与 [PROB-PACK.md §1](https://github.com/nuodeng33/open-math-lean-studies/blob/084c682fdabdd61b3dacb44b6bfecb195a22f322/MultiplicationBudget/general-degree/PROB-PACK.md)。两份原件 SHA-256 分别为 `e228fe518b830b337183564375d0b0e1c0f18d9f9537a248fc58f6365ffb57c3` 与 `1d7d10c4a60422fd9f09352e660a5304034136df9673c25d467fdb809177131b`。冻结的 20 份 Lean 源和 `check.py` 按文件名到 SHA-256 的排序紧凑 JSON 摘要为 `012346af4b190f54b5488b28cb6c6b1b38ef3333f75e601e659e2e80fe603734`。

**结论**　从当前记录取得联合秩足够大的实际输入线对，这一步通过第三关。这里用剩余域中固定旧资料的微分秩落实原文的泛型选择。没有把纤维维数定理当成额外公理。低位两次选择及精细费用见后续 LocalFlags。

## 核对范围

程序从下标零开始。完成 \(i\) 个门后，当前表的枢轴集 \(D_0\) 连同零共有 \(i+2\) 项。书稿用 \(i+1\) 标识该表之后的门，旧正枢轴有 \(i+1\) 项。令 \(c=\mathrm{loss}(\top,i)\)。`ordinary_pair` 先量化实际给定的估值环、当前表和固定行条件，再在保持旧资料的估值延拓上求两条首项归一化的输入线。新记录 \(E\) 包含 \(D_0\) 和两首项次数之和，且两条归一化坐标的联合秩满足
\[
          2(i+1)\le c+\operatorname{rank}_{\rm joint}.
\]
`Record.card` 给 \(|E|=|D_0|+1\)。首项和可能已经在旧表中，秩下界并不依赖它是新枢轴。

原稿以相对超越次数定义费用。代码采用冻结旧输入后的两个依次微分秩之和，先读第一条输入，再在第一条固定的核内读第二条。无冗余前缀中旧寄存器为基，冻结旧输入即固定该基，读当前输入系数或读其在基中的坐标有相同的核。`original_rank` 只用当前积分表的坐标能确定相应输入微分，得到所需不等式。原始的总费用界由上游 `Valid.charges_le` 保证。此处验收这一微分版本及后续需要的秩下界，没有把两种费用定义之间的抽象恒等式另列为 Lean 定理。

## 投影与秩损失

- `Cover` 在一切容许估值图上检测至少一个单位坐标。存在有限覆盖是从输入系数生成空间给出的。`reduced` 用上游射影引理给出幂模包含，`Cover.detects` 再由微分约束推出坐标变分由覆盖上的读数确定。故任一覆盖的基数支配原微分秩。
- 从基数最小的覆盖中固定 \(z\)，其余元素改为 \(h-a_h z\)，得到少一项的集合。最小性迫使某一估值图上这些新元素均消失，原覆盖又迫使 \(z\) 的读数非零。`Minimal.interpolate` 因此允许指定全部仿射比值的剩余值。无限剩余基域上的多项式恒等原理排除非零多项式同时落入扩张理想，`generic` 以避开相应乘法集的素理想和支配估值给出一组代数独立的剩余比值。
- 原估值对有理数平凡，`Rational.preserve` 保留此性质，所以新剩余域仍为特征零。`prescribe_over` 在独立坐标上构造对偶数值映射，再以形式光滑性扩张至整个域。`surviving` 用同一估值上的比值换图，从任一允许归一化读回这些独立微分，秩至多损失一。
- `segre_lower` 直接用两个非零坐标证明，双线性积阵微分再加一个标量微分已能确定两列微分。对积阵应用上一步归一化，合计至多损失二。`segre_read` 与 `pair_survival` 确保两条线在同一估值环中实现。随后才构造下一张表，计量联合秩时不会混入下一张表自身的自由度。

## 独立检验

私有副本核对 180 个既有上游源及对象，以 Lean 4.37.1、单线程、信任级别零重编译并重放 20 个本包模块。共检查 64 个具名证明、167 个常量，其中证明常量 131 个。公理依赖限于 `propext`、`Classical.choice`、`Quot.sound`。记录 SHA-256 为 `ff6428c0fe6aa4631aa5d5bdc8f2fb6acc7d5254d95be0ce4012179ba90d3a9a`。

包外私有重述 `Independent.strong_pair` 直接以 \(2(i+1)\) 为左端，保留实际两条 `Leading` 和下一步记录，并另给保持新枢轴的终态。严格编译和入口公理检查通过，重述 SHA-256 为 `1b4279b0b6f4f977c777d424d550a289bec34ff41ff9801b183a87ce581b8fde`。
