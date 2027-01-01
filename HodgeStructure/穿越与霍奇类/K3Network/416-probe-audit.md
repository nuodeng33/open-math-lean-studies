# 一次层二次式的 Lean 核验范围

对应 [408](./408-two-higgs.md) 的两次 Higgs 测量及 [414](./414-perturbation.md) 的秩界。主入口 [KSProbe.common 与 KSProbe.displaced](./ProbeMain.lean)。本包取任意无限特征零域、任意三个有限集 $I,T,P$，$x_i$ 互异，$c_i,f,g,f^2-x_i,g^2-x_i$ 全非零。

* [ProbeTotal](./ProbeTotal.lean) 中的 probe 把所有切向坐标放进一次表，再逐项平方乘对应的矩阵。只要求全体切向上的矩阵值二次式相等，极化为双线性恒等由包内证明。
* [ProbeRows](./ProbeRows.lean) 取同一份能看见所有非零差的标量读数。[ProbeRank](./ProbeRank.lean) 证明任意矩阵扰动 $R$ 时，至多有 $2\operatorname{rank}R+2b$ 个系数不等，$|I|\le\operatorname{rank}A+b$。
* [ProbeLine](./ProbeLine.lean) 从单个未丢掉的非零系数的秩一等式，求出同一算子的特征向量及其特征值。参数 $V,U$ 都是作用在列上的线性箭头，对应 408 式中的左乘 $V$ 和右乘矩阵的转置。无需它们可逆。[ProbeEigen](./ProbeEigen.lean) 以特征值对应的向量独立性给出总数上界。

于是 [414](./414-perturbation.md) 第一个断言整体通过，连同 $R$ 全部行共用一个方向时的 $p+2+2b$ 版本。只收本页所列的六份证明和 [ProbeAudit](./ProbeAudit.lean)，配以 [重编与回放脚本](./probe-replay.py)、[证明项路径检查](./PROBE-PATHS.txt) 及 [原始结果](./PROBE-VERIFIED.txt)。七模块在 Lean 4.37.1 单线程信任级别零由源码重编，通过十六条声明的三公理子集检查、common 入口到其余十五条的实际证明项路径检验、七模块本地内核重放及独立的 leanchecker --fresh。七份源码与路径检查器的八份 SHA256 已读回逐一核对。另有独立人员核过输入语义。

未把几何输入、407–412 的单值和极限过滤推理、414 取等模型或 [415](./415-common-vector.md) 去掉 $p$ 的加强计入这个 Lean 包。
