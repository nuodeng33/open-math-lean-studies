# 第五章独立数学审查　DiffuseObstruction

核对研究提交 `084c682fdabdd61b3dacb44b6bfecb195a22f322` 中 [PROB-PACK.md 首部命题](https://github.com/nuodeng33/open-math-lean-studies/blob/084c682fdabdd61b3dacb44b6bfecb195a22f322/MultiplicationBudget/general-degree/PROB-PACK.md)，原件 SHA-256 为 `1d7d10c4a60422fd9f09352e660a5304034136df9673c25d467fdb809177131b`。冻结的 13 源和 `check.py` 按文件名到 SHA-256 的排序紧凑 JSON 求得摘要 `5232b6eeffce6b84f546bed1424a6e3a9ee17c0b1c81c7566a0786ccaef4b21c`。

**结论**　一般实权分布的首部命题通过第三关。正枢轴分布的单点条件和任意足够长独立卷积的单点条件均为输入。此处核对的是由这些条件和总费用得到门数有界的方向。研究原稿中为特定预算构造分布的另一方向不在本报告范围。

## 从原始域点到统一上界

`Raw.lean` 的 `Prefixes` 从 \(\langle1,X\rangle\) 起步，在每一步取两条任意输入，要求乘积不在旧空间且添入乘积恰得新空间。两条输入按次数重新排列时，交换律保留整条前缀空间链。所有已选乘积的有限次数上确界是在取得该点后才定义的，没有给不同域点或不同门的公共次数限制。输出 \(y\) 必须在最后空间中，且全体 \(r+1\) 个系数在有理数上代数独立。这一条件是原文的域点前提。每个序列项可独立选择特征零域、候选输入、切口、支集和概率。

`raw_witness` 接受任意由非零前缀多项式实际次数组成的有限集，包含原命题限定的正枢轴支集。`Witness` 还容许多个标签落在同一次数，单点质量按累加后的 `weightAt` 控制。独立卷积 `convolution` 对所有有序 \(L\) 元组累加概率乘积。统一于所有 \(L\ge C\log_2 n\) 的界直接出现在前提中。

`bounded` 由系数独立性导出处处可继续的选择系统和原始费用和界，故 \(r\le n^2+4n+1\)，并自动有 \(r=O(n^2)\) 对趋于无穷的门数成立。任意总缺额常数 \(D\) 可放大为自然数 \(K>D\)。依 \(K,\gamma,C_0,C,\eta\) 固定 \(h,R,j\) 后，`Parameters.gates` 留出足够长的区间，`calendar` 排除高费门仍得到至少 \(\lfloor n/h\rfloor\) 个可用门。`Window.reserve` 和 `Window.many` 是按实际缺额验证的两项约束。虽然 `full_scale` 以次数参数 \(\mathrm{totalCost}(n)\) 生成数值方案，`lower` 只把低值检验界单调减到实际 \(r\)，`force` 仍使用实际分支与实际 \(r\)。这里不会引入一个虚构的高次可实现输出。

## 实权到有限均匀抽样

先选本次需要的树根卷积长度 \(L=2^{j+q}\)，再选 \(N>0\) 使
\(b=1+|\mathcal A|/N\le2,\ b^L\le2\)。
每个标签 \(i\) 重复 \(\lfloor(N+|\mathcal A|)\mu_i\rfloor\) 次，总数至少 \(N\)。每个经验质量至多 \(b\mu_i\)，包括原质量为零的标签。对同一份均匀样本，原子和指定长度的卷积原子至多各膨胀两倍。这个有限逼近只需对已经选定的 \(L\) 成立。`Parameters.long` 保证 \(L\ge C\log_2 n\)，`Parameters.tail` 将两倍 \(n^{-2-\eta}\) 吸收进有限方案的原子上界。全过程不要求 \(\mu_i\) 为有理数。

`sequence_bound` 将序列前面的有限例外和小门数情形分别纳入最大值，余项套用 `bounded` 的同一阈值。因此无需序列单调。`impossible` 再与 \(n\to\infty\) 矛盾。

## 复核记录

私有复本核对 260 个既有上游源和对象，Lean 4.37.1 单线程、信任级别零重编译 13 模块并逐模块重放。共 37 个具名证明、129 个常量，其中 95 个证明常量。公理依赖均限于 `propext`、`Classical.choice`、`Quot.sound`。复核记录 SHA-256 为 `31d26583cec96a63dde1fe42669d94316c996df8700ad51833c14a1c8e3d7e87`。

额外以包外 `Independent.raw_bound` 重述。域和前缀逐项存在，支集取正枢轴，概率、卷积和 \(\log_2\) 均展开。大 \(O\) 直接作用于实数差 \(n^2+4n+1-r\)。其绝对值支配对应的自然数截断量，足以调用 `sequence_bound`。该入口严格编译及公理检查通过，私有重述 SHA-256 为 `3c455475494a2785bcc741a741ec664601c932314a9b90570f39d4237ad96905`。
