# 一套固定的五层箭头与全部带号相消

第 611 份的图有八个顶点，分五层排列。每次二步比较各自有一套方便的法坐标。这里验证同一枚箭头在几组比较中确实可以固定一次。`KSFive.all` 取两份输入，正向图在第 4 号图表，反向图在第 5 号图表。中间相遇的四个图表编号为 0 至 3。这些均为底层空间上的加法群复形。

## 支撑标签

条分辨取自 KSChainMaps。在每个覆盖点 $z$，记 $A_z$ 为双法向的 Koszul 条分辨，$B_{i,z}$ 为一对法向的分辨，$P_{p,z}$ 为只有整空间系数的分辨。$i,p$ 各取两个值。每张支撑平移有自己的法向位移，微分使用减去该位移后的法坐标。源两层按平移标签取直和，靶两层取乘积。这里先按一张标签取条分辨，随后才取直和或乘积。

首步从每个双标签保留一个标签，从第二步开始依次忘掉最后标签、复制到每个标签、复制到新增的第二个标签。`KSLane.composeStart`、`composeMiddle`、`composeEnd` 对单生成元逐个计算复合。`KSBlock.single` 确认只涉一张支撑的箭头不依赖另一张标签。中间比较是直和到乘积的矩阵，用每对独立标签读取一项，未使用无穷和。

`KSAssembly.all` 逐个比较八组二步乘积。在法向尚未换元前，每组同伦都来自同一张三次 Čech–Koszul 表，所有覆盖点和标签共同使用这一张表。

## 整图使用同一套映射

记 $S_{st}$ 为条生成元的换图映射。它只把顶点组 $w$ 变成 $Q_{st}\circ w$，其中 $Q_{st}$ 为原计算使用的整格换基。`KSRecode.inverse` 与 `relation` 给出逆与链映射恒等式。`enter`、`leave`、`enterDual`、`leaveDual` 用原始单箭头及其所有系数对偶逐项核验换图公式。

例如从图表 $s$ 中的单支撑出发，经全支撑，到图表 $t$ 中的另一单支撑。在交叉图表 $r$ 中记两次映射为 $f_r,g_r$。`KSPorts.crossing` 给出
$$
 g_t\, S_{st}\, f_s =
  \left(\prod S_{rt}\right)\,g_r f_r\,\left(\bigoplus S_{sr}\right).
$$
`KSSpine.diagonal` 和 `diagonalDual` 在实际的四个交叉图表及正反两条链上实现这条公式。`KSPorts.carry` 证明换图同时保留非零检测与差的同伦。特别地，`KSSpine.twoSided` 给出的每一组比较都保留原始三次表对全部标签的共同作用。选择三次表的量词在覆盖点量词之前。

## 两个带号图

分别记未加符号的四组箭头为 $a_i,b_{pi},c_{pj},d_j$，其中 $i,p,j$ 都取 0 或 1。正向的四组矩阵依次为
$$
  ((-1)^i a_i)_i,\quad
  (b_{pi})_{p,i},\quad
  ((-1)^p c_{pj})_{j,p},\quad
  ((-1)^j d_j)_j.
$$
反向时首末两组仍采用上述约定，中间两组把 $(-1)^p$ 改乘在 $b_{pi}$ 上。`KSFive.degreeOne` 验证各组矩阵与内微分反交换。`KSFive.vanishes` 验证每一对相邻矩阵的乘积都加法链零同伦。由前面的三次表得到的结论比逐点存在同伦更强，此处是其逐点矩阵推论。

原点的法方程全为零。借助已核验的各支撑顶槽检测，每个未带号的二步路径在原点均非零同伦。`KSPairs.both` 由复合反推两枚因子也都不可能为一次边界，因此 `KSFive.all` 还保证全部一次箭头在原点仍然非零。这项检验仅使用覆盖上的条复形和加法同伦。

## 范围

这里没有由逐点结论直接推断解析层上或导出范畴中的结论。尚需核验整数分次、全纯函数模、等变层下降及导出态射的比较。后续的 Fourier 变换、稳定性和代数化也仍有独立要求。

## 复核

在本目录运行

```console
python -B verify.py --packages /path/to/.lake/packages
```

依赖同级 Nine、KSFull、KSSpectral、KSMotion、KSEnergy、KSTorus、KSTheta、KSSigma、KSOuter、KSHeight、KSTower、KSTag、KSLocal、KSJoint、KSCover、KSCup、KSSheets 和 KSChainMaps。Lean 4.37.1，逐项 `-j1 --trust=0 -DwarningAsError=true` 重编 681 个本地模块，检查 274 个声明的公理在标准三公理内，核验 356 条证明路径和本地导入闭包，最后 `leanchecker --fresh KSFullAtlasAudit`。
