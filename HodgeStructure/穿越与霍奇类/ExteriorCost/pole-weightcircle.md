# WeightCircle。由平衡辛特征标的前两个偶系数导出统一半径幂和反向限制

本包核验 [381](./pole-symplectic.md) 式 (3) 已给出的特征标截断之后，到 [382](./pole-abelian-price.md) 的半径选择数式，以及 [383](./pole-abelian-lower.md) 的平衡行下界数式。它直接使用有限概率表和任意多行最高权，没有以所求的期望下界作前提。

## 模型

[WcRank](./WeightCircle/WcRank.lean) 每行 Row 的 n 是 $g>0$，weight 是 $g$ 个自然数构成的非降列，按手证的逆序列出，故 $r_i=i+1$ 从零计号。总和的一半在全表上记为 length，$G_*=\sum g(2g+1)$ 记为 width。表的指标只须是有限类型。

[WcJet](./WeightCircle/WcJet.lean) 的 Jet 记常数项为一的偶级数在二次、四次的两项系数；mul 和 batch 取乘积截断，其中 batch 的交叉项用总和平方减去平方和再除二。trace2、trace4 分别为取对数后的对应项乘二及二十四。[WcWeyl](./WeightCircle/WcWeyl.lean) 的 weyl 按 381 式 (3) 书写。每行的 before、after 分别代入基本行与加了最高权的行。

[WcInput](./WeightCircle/WcInput.lean) 的 Match 给有限概率表 $p_i$ 及非负读数 $v_i$，几何上是权的绝对值，满足
$$
        1+\tfrac12\mathbf E v^2 t^2+\tfrac1{24}\mathbf E v^4 t^4
                   \quad\text{乘以全表 before 后等于全表 after}
                              \pmod{t^6}.
$$
mean 为 $\beta=\mathbf E v/2$。此截断恒等来自手证的 Weyl 特征标展式与不同因子相乘。

## 入口

* [weight](./WeightCircle/WcPrice.lean) 对正长度 $s$ 推出 $sG_*+4s^2 < 12\beta^2 G_*$。这里由整权行按同序及二次求和得四阶累积量非正；数式取严格号用的是二阶之和的正余量。没有在 Lean 里主张四阶累积量本身严格负。
* [radius](./WeightCircle/WcCut.lean) 在上述同一输入下，若 $d>0$，且 $12sG_*\le d^2(G_*+4s)$，即得 $d\beta>s$。这是 382 吸收加项所用的严格界。
* [obstruction](./WeightCircle/WcLower.lean) 对单行总和 $2q>0$、每项不超过 $2q/g+1$ 的表，由 $d\beta\ge qg/(2g+1)$ 推出 $9d^2\ge\min(q,g^2)$。左边前提在 383 由纯型量所需支出及具体向量给出。这里只核从该前提出发的反向数式。

## 范围及实跑

[复跑脚本](./WeightCircle/verify.py) 按 Lean 4.37.1、固定依赖、零信任、单线程、警告视为错误验证。十七份模块，五十五个 theorem，九十份声明公理审计，六十一条入口证明项路径，逐模块回放及 WcAudit 全新回放通过。[日志](./WeightCircle/AUDIT.txt) 的 SHA-256 为 72DF0EE42E40099C0F1A4C581326184C89B52FBB2880807C5374C393B927E7A7。

没有形式化 Weyl 公式、Cauchy–Binet 展开、定量非发散、表示的几何识别或解析循环。预算下界未用于一般解析代价。
