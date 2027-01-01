# 过滤共轭、二次转移和局部修正的 Lean 核验范围

对应 [215](./215-exact-critical.md)、[216](./216-square-residue.md)、[219](./219-fiber-repair.md)。核验记录在 [REES-VERIFIED.txt](./REES-VERIFIED.txt)，脚本 [rees-replay.py](./rees-replay.py) 使用锁定的依赖与 Lean 4.37.1，证明源以 --trust=0 和单线程从临时目录独立编译，开启警告即错误。共八个本地模块、四十条声明的公理检查、三十九条证明依赖路径、全部本地模块重放及 leanchecker --fresh ReesAudit 均通过。单独观察程序 [REES-PATHS.txt](./REES-PATHS.txt) 不被证明模块导入。核验所用允许公理为 propext、Classical.choice、Quot.sound。

* [ReesScale](./ReesScale.lean) 对任意交换环和自然数权，按位置置换 $A_{ij}\mapsto w^{b+v_j-v_i} A_{ij}$。负指数位置须原先即为零。验证乘积、逆、各次幂与矩阵迹相容，不需要除以幂零参数。
* [ReesPower](./ReesPower.lean) 从 $M^a=w^{a-1}F$ 与 $F$ 保过滤直接推出总指数 $a(b+1)-1$，并核验临界多一格时的另一公式。二次时在最后只余伴随分次上的误差。
* [ReesBlocks](./ReesBlocks.lean) 对 $z^2=w$ 在两份自由基上的乘法矩阵，真正计算受限标量的乘积、平方与迹。将其复制两份后给补项接上伴随矩阵，输出平方恒等式及四倍一次迹的标量因子。这里用普通交换环和普通矩阵，未将微分分次的 Atiyah 类实现为 Lean 对象。
* [ReesRepair](./ReesRepair.lean) 证明 $U^2=w^{2h-1}J$ 时线性修正、二次修正的代入与四次幂零。修正等式是充分条件，未假定它在全局可解。
* [ReesCut](./ReesCut.lean)、[ReesSmith](./ReesSmith.lean) 给定左、右可逆分解及参数的消去性质，取指数 $<h$ 的左侧投影，得到同余模 $w^h$ 的平方零矩阵。这一步在截断主理想环上的分解存在由 219 的手证提供。
* [ReesAll](./ReesAll.lean) 的入口 KSRees.local_result 把二次转移、权、末层误差和局部求解接在同一张条件表内。此处权基与块基同时给定，只验证它们在同一矩阵上满足所列条件时的推导。该模块还核验插入修正后的迹变化与临界位置上单位根乘幂等的恒等式。[ReesAudit](./ReesAudit.lean) 列出本包检查的全部声明。

没有形式化外积过滤的几何存在、实际丛的全局过渡、对数留数、临界位置的核像商公式及有理霍奇类的代数性。局部修正即使逐点都成立，仍会遇到 219 的全局障碍。
