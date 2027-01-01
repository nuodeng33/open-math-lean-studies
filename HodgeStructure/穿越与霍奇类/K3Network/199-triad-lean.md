# 椭圆底的整数关系、外幂系数与分组门槛核验范围

沿 [188](./188-elliptic-weights.md) 至 [190](./190-block-sums.md)。只在有限组合与整数群环系数抽取上作了 Lean 4.37.1 核验，未把反常层范畴、辛单值闭包、节点几何及奇异支撑的上同调变换写成 Lean。

* TriadDiff。任意交换群 $G$ 中给定 $I\times\mathrm{Fin}\,3$ 的点，以每个指向零的整数表逐行恒定为输入。推出点互异，所有非对角有序差两两不同。
* TriadSimple、TriadOpp。在同一输入下，每个允许长度都有一枚子集的和只由该长度的此枚子集给出。正长度严格小于总数一半时，至少一枚子集的和的相反数不出现在同长子集和中。
* TriadEuler。对全部 $n,k$ 有 $\sum_{i=0}^k(-1)^i(i+1)\binom{n+2}{k-i}=\binom nk$，并与八十七槽的四倍秩公式相接。此处只验证从 188 给出的 Euler 交错和到秩的整系数恒等式。
* TriadRanks、TriadBlocks、TriadLink。证明二项系数相等时下标相等或互补。以手证给出的实维界与顶次时同秩成对为输入，证明奇总数、至少三组时必须严格越过等号。分为八十六组时，单有 $86\le2d$ 仍允许 $d=43$，这里的配对排除将其提高到 $d\ge44$。核读路径从这一实例同时回到系数抽取和下标刚性。

[核验记录](./EULER-VERIFIED.txt) 使用 [回放脚本](./euler-replay.py)，从本目录运行 python euler-replay.py --packages 指定与脚本相符的 Lake 依赖目录。八个本地模块重新构建，含 TriadAudit。三十条声明只用标准公理子集，二十六条指定依赖路径独立核查通过，八模块局部重放及 leanchecker --fresh TriadAudit 均通过。观测脚本 [EULER-PATHS.txt](./EULER-PATHS.txt) 不被证明模块导入。三点关系的几何来源仍依赖 188 的手证。
