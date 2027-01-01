# 十九与三的另一种压缩及有限判断的 Lean 重放

* [272](./272-three-letter-compression.zh.md) 不再枚举五十八份四字。三个位置和一份适用于任意高层的剩余类论证即可压到 $228$，再验两种小表得到 $114$ 层的五十九个候选。
* [273](./273-two-probes.zh.md) 在十九个坐标中先以一个整数泛函取极值，余下七个记录只需另一份点积就可以拒绝全部外层。
* [274](./274-eighteen-bits.zh.md) 将两块的平衡限制为十八位串，核验必经五字。没有使用位串无碰撞的假设。
* [QuestProof](./QuestProof/AUDIT.txt) 使用 Lean 4.37.1，验证脚本见 [verify.py](./QuestProof/verify.py)。在独立目录从源码重编本地三十二个模块，设置 --trust=0，单线程。核对七十四个定理的依赖公理均在标准三公理内，以另文件追踪六十四条证明项引用路径。又对这三十二个模块逐模块回放，最后执行 leanchecker --fresh QuestAudit。

**界限**。形式化覆盖有限检验、离散化后适用于任意倍率的若干引理及该阶段的归结。主要入口为 Quest.quotient、Quest.excludesTwo、Quest.testHigh、Quest.exterior、Quest.keyBlock。没有在本包内形式化 [268](./268-boundary-nineteen.zh.md) 的整边界、[269](./269-age-compression.zh.md) 的特征平均、[270](./270-second-carrier.zh.md) 的有理投影或 [271](./271-template-multiplier.zh.md) 的补列与代数几何。不得将本包视为费马簇整霍奇猜想或一般有理霍奇猜想的形式化证明。
