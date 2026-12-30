# 不假设旧大像时的线性与组合核验

对应[数学手证](../PrymAnyBase/README.md)。用 Lean 4.37.1 运行 `python verify.py`。在临时目录逐模块以 `--trust=0 -j1 -DwarningAsError=true` 重编，5 个模块，17 个命名声明的公理上界为标准三项，9 条证明项路径，另有本地模块和 `leanchecker --fresh` 回放。见 [AUDIT.txt](./AUDIT.txt)。

* [Commutant](./PrymAnyBase/Commutant.lean) 将剪切交换条件按矩阵单位展开，结合旧块无固定向量推出整个交换矩阵为标量。
* [Reflection](./PrymAnyBase/Reflection.lean) 核验具有唯一例外特征值的张量表不可能有两个非单维因子、二点和的选取、恢复和奇数阶群上的两倍零。
* [Separation](./PrymAnyBase/Separation.lean) 在两点谱给出的加法条件、共同平移和总相遇秩零唯一性假设下，恢复完整标记和未分歧位置。
* [Block](./PrymAnyBase/Block.lean) 在单坐标平移可由共轭传送的输入下，生成全部坐标平移，并检查新旧维数差。

本包的前提来自几何手证。未在 Lean 中形式化 Frobenius、Hodge、Hilbert 特化或整张塔的存在与单值。
