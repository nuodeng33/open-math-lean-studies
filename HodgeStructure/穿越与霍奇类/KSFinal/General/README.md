# 任意秩的正二平面检验

设 $n\ge 2$，取签名 $(2,n-2)$ 的有理对角二次空间。前两个正轴各有长度平方一，其余轴的长度平方可为任意负有理数。这一模型包括具有两条正单位有理正交轴的情形。在指定的有限组实子域 $K_i$ 里，每个域选一个坐标在其中的正单位正交标架。要求选定的有限标架同时识别标准表示中**所有次数、所有有理数组**的无穷小不变性。

**充要条件为 $\sum_i [K_i:\mathbb Q]\ge \lceil n/2\rceil$。** 允许坐标在多个样本之间关联时，相应的有效条件是共同坐标代数的有理维数至少为 $\lceil n/2\rceil$。下界只需一次张量，上界由同一个小有理参数产生整个标架族。

| 入口 | 内容 |
|---|---|
| [field_law、tied_law、exact_domain](KSFinalGExact.lean) | 独立坐标域、有限维共同坐标代数及带逐点取值的共同系数代数的结论 |
| [rank_twenty_one](KSFinalGExact.lean) | 秩二十一、签名 $(2,19)$ 的确切阈值十一 |
| [one_eleven、eleven_rational、ten_rational_fail](KSFinalGEleven.lean) | 一个 $\mathbb Q(\sqrt[11]2)$ 标架、十一个有理标架、十个有理标架不足 |
| [Frames.detect、Chart.punctured](KSFinalGTensors.lean) | 检验任务的完整量词及共同参数的存在 |
| [Shape.layers](KSFinalGGeneration.lean) | 每一对负轴携带的两个不同阶方向如何同时恢复 |
| [Shape.turn_entry、Shape.first_value](KSFinalGFirst.lean) | 正二平面生成元的矩阵项与标准表示的一阶张量作用 |
| [Frames.necessary](KSFinalGLower.lean) | 低维坐标代数必遗漏一个有理向量 |

[关联样本](TIED.md)解释不同坐标限制和秩二十一的含义。[构造的数学推导](../Budget/GENERAL.md)另给出有限候选数上界，本目录核验存在性，没有形式化该候选数上界。形状用两个自然数 $m,r$ 编码，满足 $r\le m\le r+1$ 和 $n=m+r+2$，负轴分为 $m$ 条和 $r$ 条，用 $m$ 个非单位系数恢复。

与八维空间的三十二维旋表示分开，本目录从标准表示的矩阵输入出发，不依赖三十二维表。K3 曲面上的几何实现及相应代数循环的存在不在形式化范围内。

## 核验

在本目录运行 `python -X utf8 verify.py`，可选 `--packages /path/to/.lake/packages`。使用 Lean 4.37.1 与锁定依赖，20 份源码在新建临时目录中以 `--trust=0 -j1 -DwarningAsError=true` 重编。公理清单逐项核对 194 个声明，允许 `propext`、`Classical.choice`、`Quot.sound`。[只读观察器](PATHS.txt)核查 103 条指定的实际证明依赖，随后 `leanchecker --fresh KSFinalGeneralCheck` 在新环境回放导入闭包。[核验记录](verified.txt)包括源码散列和核验输出。
