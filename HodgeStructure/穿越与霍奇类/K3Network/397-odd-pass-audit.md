# 奇数位置上的整张表已经够用，局部环双向运算的内核核验

见 [389](./389-one-pass.md) 的代数部分。Lean 入口 [KSOdd.one_pass](./OddPassMain.lean)。使用任意交换含幺环 $R$、任意有限指标集 $J$，以及包含于 Jacobson 根基的理想 $I$。每枚 $i\in J$ 有两项 $x_i,y_i\in I$；要求 $\sum_i(x_i+y_i)=0$，并有单位 $u$。

设 $b_i=1+\sum_j H_{ij}x_j$。在下述正则条件下，已验等价为

* 存在两份 $p_i,q_i\equiv1\bmod I$，$\sum_i(p_i x_i+q_i y_i)=0$，且 $u\prod_i(p_i q_i)$ 是原环中的平方。
* 存在对角为零的交替阵 $H$，使 $u\prod_i b_i$ 模理想 $(b_i x_i+y_i)_i$ 是平方。

[RegularCuts](./OddPassRecover.lean) 的输入是，对每份 $l_i,q_i\equiv1\bmod I$ 且 $\sum_i q_i(l_i x_i+y_i)=0$，$x_i$ 按任意顺序在商 $R/(l_i x_i+y_i)_i$ 中逐项为非零因子。具体用 [RegularModulo](./OddPassBasics.lean) 的理想成员蕴含式表示。此条件用于从第一项推出第二项，逆向不需要。正是这一带权关系使横切只用 $|J|-1$ 个方程；没有为任意不相容的 $l_i$ 假定正则性。

[交替生成](./OddPassKos.lean) 按有限集归纳直接证明 Koszul 一阶关系，带原环系数提升。[校正](./OddPassChange.lean) 用 Nakayama 引理控制新旧理想的包含。[整体回收](./OddPassRecover.lean) 取 $l_i=p_i/q_i$，在两份理想间传递平方根。[补全](./OddPassFill.lean) 对每一步当前单位直接加上所需理想生成元的倍数，证明乘积等于目标乘一个实际平方。这一步与并行 normal BranchNorm 的结论配合，但包内不依赖该包，使用独立的未归一化参数递推。

[核验脚本](./oddpass-replay.py)、[公理审计](./OddPassAudit.lean)、[路径检查器](./ODDPASS-PATHS.txt)、[原始记录](./ODDPASS-VERIFIED.txt) 都在本目录。Lean 4.37.1 的七模块从源码单线程信任零重编，十八条定理仅用 propext、Classical.choice、Quot.sound 的子集。唯一主入口沿实际证明项读到其余十七条。局部回放和 leanchecker --fresh 全过。七份源码与路径检查器的八项 SHA256 已逐个读回。

没有在这个包里证明 331 的几何光滑性、原点参数导出上述正则条件、函数域平方根的正规延拓、390–391 的度数和 332 的最终几何推前。也未选出一张在原几何中成功的表。
