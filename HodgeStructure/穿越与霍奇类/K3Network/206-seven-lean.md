# 七层抽取矩阵和幂零次数核验范围

对应 [200](./200-bilinear-defect.md) 和 [201](./201-seven-layers.md)。[本地核验记录](./SEVEN-VERIFIED.txt) 由 [seven-replay.py](./seven-replay.py) 产生，使用与其中固定版本相符的 Lake 依赖目录和 Lean 4.37.1。十个本地模块含 SevenAudit，四十一条声明、四十一条证明依赖路径的独立观察、局部重放及新的 leanchecker --fresh SevenAudit 均通过。观察程序 [SEVEN-PATHS.txt](./SEVEN-PATHS.txt) 不被证明模块导入。

* SevenData、SevenBase。矩阵 $T,D$ 整数输入、保留后七维、交换子杀后七维且像在后七维。十四维模型中，若 $[C,T]=T$ 且 $C$ 保留后七维，则该类 $D$ 的全部正次矩消失。
* SevenPowers、SevenMoment。计算 $T^2$ 至 $T^7$，$T^6\ne0$、$T^7=0$，给出所有非负整数 $i$ 上的 $\operatorname{tr}(DT^i)$，且对任意加法交换群中的系数，七项加权和恰为一次项的负值。所有逐表求值都在内核中进行。
* SevenTransfer、SevenBasis、SevenAll。迁移到任一非零交换环，此表仍无上述 $C$。给出一对整可逆基变换及三链长度 $2,5,7$ 的移位恒等式。入口是 KSSeven.seven。
* SevenNil、SevenThick。对任意交换环上一列平方零元，证明 $\prod_i(1+x_i)-1$ 的第 $m$ 次幂为 $m!\prod_i x_i$，再高一次为零。递归取平凡平方零扩张，实际构造第 $m$ 次幂非零的交换环例，入口 KSSeven.exact_power。这里没有将 200 的几何参数局部环及它的幂零根基形式化。

尚未在 Lean 录入任意指标六的分级定理、Dolbeault 计算、射影丛公式和完整的几何存在性。这里的七为取迹表的幂零层数，核验结论不含有理霍奇猜想。
