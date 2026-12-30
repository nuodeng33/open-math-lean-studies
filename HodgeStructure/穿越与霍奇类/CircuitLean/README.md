# 一条全支撑关系的整指数与普通表的全部核

对应[共同属一扭子积稿](../CircuitGeometry/01-整生成与额外位置.md)第 4 至 8 节及[任意多位置稿](../CircuitGeometry/02-任意多个曲面位置.md)。本包的主端点是 [CircuitLabels.joint_result](./CircuitJoint.lean)。下方准确给出模型、输入、结论及几何核验边界。

## 主端点

$I$ 是任意非空有限线序位置集，$V$ 是任意无整挠加法交换群，$n$ 是任意大于一的整数。给两份标在同一组普通行上的整向量表 $f_0,f$，第二份另有 $g\in V$。两份表均在 $V$ 里只为简化记号，不要求其整张成有任何关系；也可把不同的群分别作为直和中的两个分量。

普通行由一个对合和其部分不动点组成。非平凡二循环代表一条匹配边，不动点有两种单标签 $F,h$。只用有效行整生成的子群记 $\mathcal O$，其在 $V$ 中的饱和记 $\mathcal H$，也就是某个正整倍数落入 $\mathcal O$ 的所有向量。

假设下节中的输入。给两个允许实现的加法子群 $P_0,P\subseteq V$，已知各自所有普通行都有代表。另给 $z\in P$，已知 $g-z$ 在第二份普通表的整张成里。则主端点同时证明
$$
 \mathcal H_0=\mathcal O_0\subseteq P_0,
 \qquad \mathcal H\subseteq P,\qquad
 \mathcal H=\mathcal O+\mathbb Zg,\qquad
       t g\in\mathcal O\iff n\mid t\quad(t\in\mathbb Z).
$$
并显式证明 $g\in\mathcal H$ 且 $g\notin\mathcal O$。因此第二份表的饱和模普通整张成是由 $g$ 生成的 $n$ 阶循环群。证明对合数保留全部素数幂，不止判断每个素因子是否出现。

## 输入与实际几何的对照

1. 对每个 $p\nmid n$ 和每张行，给出一个到 $\mathbb Z/p$ 的加法检验。它在本行上非零，且其它未被杀掉的行都须严格多用配对位置。这是 [Off 与 Separated](./CircuitObserve.lean) 的条件。几何上用单模超越格中互相正交的向量块检测匹配，余下位置用代数格的对偶基。错误地把所有二槽对应都看作纯超越类会漏掉高层污染，Lean 允许这些污染且按层消去。
2. 对每个 $p\mid n$，给定接收位置集 $S$ 与逐槽标签读数 $q(i,j)$。在 $i\in S$ 时读 $F$ 为零、标签 $j$ 为 $q(i,j)$；在 $i\notin S$ 时读 $F$ 为一、所有标签为零。单 $h_i$ 读自己的标签，边 $\{i,j\}$ 读成 $F_i$ 乘 $j$ 处的标签 $i$ 与 $F_j$ 乘 $i$ 处的标签 $j$ 之和。要求有一个加法检验，在每张普通行上取这些局部因子的乘积。第一份表允许任意 $q$；第二份要求每个接收位置的标签读数和为零。几何中分别来自标签独立与唯一一条全系数一的关系。为统一号，**每条边使用 $-D_{ij}$**，故第二份额外元为手证的 $g=-G$。
3. 第二份表在每个坏素数还有一个加法检验，它在所有普通行上为零，在 $g$ 上为负一。实例如取手证式 (7) 的 $g_1\prod F_l$ 坐标后改号。普通行检验在额外元上的值任意。
4. [Coordinates](./CircuitJoint.lean) 的输入为整分解。仅有一枚 $h_i$ 的行写成 $nH_i+D_{ii}$，仅有一条边的行写成 $D_{ij}+D_{ji}-nE_{ij}$，其它位置全为 $F$。每个 $i$ 有 $\sum_j D_{ij}=nZ_i$。给定 $g=\sum_i(H_i+Z_i)-\sum_{i<j}E_{ij}$。在手证中，$D_{ij}$ 这个局部名字表示将 $\delta_j$ 放入槽 $i$ 且其余位置放 $F$ 的张量，$E_{ij}$ 放共同格的双槽逆张量，$H_i$ 放 $g_i$。Lean 逐行计数推出需要的整数恒等式。
5. $z$ 在手证中来自共同纤维和映射的原点逆像闭包。**这份循环的构造、相对 Leray 计算和所有几何输入仍是手证**。本包没有把霍奇猜想本身形式化，也不声称可以凭单独的整格数据强迫几何循环存在。

## 证明结构

* [CircuitFactors](./CircuitFactors.lean) 和 [CircuitExpand](./CircuitExpand.lean) 把一、二槽局部乘积实际展开为配对表。
* [CircuitLabels](./CircuitLabels.lean)、[CircuitProbe](./CircuitProbe.lean)、[CircuitSingleton](./CircuitSingleton.lean) 从接收位置及其标签唯一恢复行。若至少两位置接收，每一位置都可以选择另一个接收位置作为不会被用到的标签，平衡其行和后单独隔离一个系数。
* [CircuitKernel](./CircuitKernel.lean) 的 one_relation 给出全部居中检验的核。它在所有仅有一个 $h$ 或仅有一条边的行上取共同常数，其余全为零，双向成立。底环是任意交换环。
* [CircuitBlock](./CircuitBlock.lean)、[CircuitJoint](./CircuitJoint.lean)、[CircuitObserve](./CircuitObserve.lean) 完成替换列的整恒等式及模素数检验。[CircuitPrime](./CircuitPrime.lean)、[CircuitSaturate](./CircuitSaturate.lean)、[CircuitIndex](./CircuitIndex.lean)、[CircuitCompare](./CircuitCompare.lean) 逐素数除去分母、恢复精确阶数。
* [CircuitProper](./CircuitProper.lean) 的 proper_reads 证明任一真子集上的任意非居中检验可补成一份居中检验，对这个子集的全部支持行同时给出相同读数。proper_unique 证明这样的表仍有唯一性。
* [CircuitLattice](./CircuitLattice.lean) 给出使用的整群定义。[CircuitAudit](./CircuitAudit.lean) 输出全部受核验声明的公理。

## 核验

使用 Lean 4.37.1 和 [verify.py](./verify.py) 指定提交的已编译 Lake 依赖，在本目录执行
```powershell
python verify.py --packages '../Lean/.lake/packages'
```

脚本于空目录用 `--trust=0 -j1 -DwarningAsError=true` 重编，检查 109 份声明、70 条实际证明路径及 16 个本地模块回放，再执行 `leanchecker --fresh CircuitAudit`。见[核验记录](./AUDIT.txt)与[独立观察器](./PATHS.txt)。
