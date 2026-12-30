# 标记点、碰撞、相位与完全交的若干严格计算

配读[任意多标记的数学手证](../ManyEdges/README.md)。进入当前目录，在 Lean 4.37.1 和 Python 3 下执行 `python verify.py`。仅依赖 Lean 自带环境和同目录模块。脚本以 `--trust=0 -j1 -DwarningAsError=true` 全部重编，核对 61 个本地声明的公理和 20 条依赖路径，再由 leanchecker 回放本地模块及入口的 fresh 回放。见[已运行记录](./AUDIT.txt)。

## 核验的内容

1. [Local](./MarkedTwist/Local.lean) 在一般交换环上将同时共轭的两个坐标公式写成一个秩一改变量，检查其在主项、关系和特征值上的作用。[Rays](./MarkedTwist/Rays.lean) 验证单位行的共同核、相邻配对和剩余商中两列的独立性。对应用于[第一份](../ManyEdges/01-每对标记各自一次的算术碰撞.md)与[第二份](../ManyEdges/02-部分分歧仍给不可约性.md)的代数。
2. [Labels](./MarkedTwist/Labels.lean) 在一般整数模上恢复同边和的所有坐标至一个二阶平移，并处理四点时三份和独立改号的八种情况。[Sign](./MarkedTwist/Sign.lean) 验证半周期平移不能翻转高维纯型，四点时只能整体反向。对应[第五份](../ManyEdges/05-用同一批碰撞识别全部共享表示.md)。
3. [Example](./MarkedTwist/Example.lean) 对[合格六点](../ManyEdges/AUDIT.txt)证明 `every_prime`。任给一个要避开的自然数，任一标记对都有不同于该数的素数，该对恰模素数相同而模平方不同，其他对一概不同。素性通过因子检验并从有限试除提升到所有自然数因子。实际对同一对给出两枚不同素数，不要求先给具体覆盖次数。
4. [Divided](./MarkedTwist/Divided.lean) 在任意域的任意互异列表上，以差商递推证明 `vandermonde`。系数取节点差乘积的逆，乘任意个一次式后再乘一个单项式，在总次数不超过点数减二时求和值为零。这正是[第八份](../ManyEdges/08-任意余维的范德蒙德完全交与光滑阿贝尔覆盖.md)曲线乘积态射的方程。
5. [Subdivide](./MarkedTwist/Subdivide.lean) 对[第九份](../ManyEdges/09-坐标商的射影环面解消也保留全部混合幂.md)的墙细分给出整数下降和良基性。`split_model` 从旧面约束推出局部新生面严格更小。`no_infinite_splits` 验证任意有限多重列表上按最大值及出现次数的下降不能无限进行。

## 未核验的内容

上述代码不导入数域的 étale 基本群、几何单值比较、Lie 群分类、Deligne 或 Aoki 定理及环面簇理论。关于这些几何对象、密度极限和最终普通有理霍奇类的证明仍需独立审阅。有限标记检验的完整性仅针对所给六点和所有单个要避开的素数。
