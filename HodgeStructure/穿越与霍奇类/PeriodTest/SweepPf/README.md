# 自配对幂的过滤下界

本包处理第 241、243 份手证的多重交替部分。主入口为 [filtration、top_vanish、rank_forced](./SweepPfFiltration.lean) 和 [attained](./SweepPfAttain.lean)。

任意特征零域 $K$。设 $U\subset E$ 为维数 $h$ 的子空间，$Q$ 为任意双线性型。取 $2k$ 个向量，重排后两两配对，乘全部配对值再乘置换符号。在几何应用中，$E=F^{-1}/F^1$，$U=F^0/F^1$。每组输入中落在 $U$ 外的向量不多于该项的形式次数 $s$。

1. [pairs](./SweepPfPairs.lean) 直接定义了这份乘积，并证明全体带号值之和就是乘积型的交替化。本包使用 $(2k)!$ 份带号配对，没有先按匹配去重。
2. [min_degree](./SweepPfBudget.lean) 证明带号和非零时 $s\ge 2k-h$。所有标记向量都在 $U$ 内，若超过 $h$ 个则全体输入线性相关。该结论通过 [coefficient_zero](./SweepPfCoefficients.lean) 对这些输入产生的整张置换值表的任意有限线性组合仍成立。
3. 对任意系数位置集 $T$、次数函数及子空间 $B\subset K^T$，设各置换的带号结果 $c_\sigma$ 模 $B$ 都等于 $y$。假设每个位置的整张带号值表满足第 2 项的线性组合条件。[average_low](./SweepPfAverage.lean) 和主入口给出 $y$ 模 $B$ 的一份代表，所有 $s<2k-h$ 的系数同时为零。若次数均不超过 $k$ 且 $h<k$，则 $y\in B$。当 $h=k$ 且 $y\notin B$，有一个次数恰为 $k$ 的位置允许一组全部 $2k$ 向量线性独立的输入，其中恰标记 $k$ 个落在 $U$ 的向量。

第二段的几何对应中，$T$ 可用总 Čech 复形各分量的局部取值，$B$ 取全微分的像。不同带号配对在上同调中相同、极限混合霍奇结构、无极点代表、普通或对数复形的比较、支撑及真实循环部分都在手证中。本包没有形式化这些输入，也没有证明一般霍奇猜想。

## 重放

使用 Lean 4.37.1 和 [verify.py](./verify.py) 内锁定的已构建依赖。将各包的共同父目录传入下列命令。

    python verify.py --packages <path-to-.lake/packages>

验证脚本在空临时目录以 --trust=0 -j1 -DwarningAsError=true 重建六个数学模块及一份公理检查模块。检查 22 个显式声明，含 15 条定理，白名单为 propext、Classical.choice、Quot.sound。另查两处主入口通往其余 20 份声明的实际证明项路径，逐模块重放，再以 leanchecker --fresh SweepPfAudit 重放依赖。记录见 [AUDIT.txt](./AUDIT.txt)。
