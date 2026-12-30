# KSFull · 支撑上的局部 Koszul 复形与逐次最小秩

`KSSiteRanks.both` 取两张图的十六个顶点。对每一张图，任取顶点和支撑上的点，在覆盖空间选取该点的提升。取出全纯模层复形的茎后，得到下表中的有限自由模型。顶点编号从零开始。

|顶点|次数 $-2$|$-1$|$0$|$1$|$2$|
|---|---:|---:|---:|---:|---:|
|0、1|0|0|16|0|0|
|2 至 5|0|4|8|4|0|
|6、7|1|4|6|4|1|

每行对应的总数都是 16。更强的是，表中各列的数字在同一个模型上同时取到。任意另外一个 K-投射复形，只要它在局部环模的导出范畴中以给定茎为直和因子，其每一项的任何有限生成组都至少要有该列那么多元素。

## 茎上的真实收缩

`KSPartial` 允许降一次的同伦只在一点附近定义。`KSHeld` 取 KSUniform 给出的环中恒等式，在所有平移标号共同适用的邻域内得到
$$
dH+Hd=1-\iota_m\pi_m.
$$
其中 $m$ 是留下的唯一活动标号。`KSActiveLabel` 对有限支撑直和与任意乘积分别构造投影、包含和同伦。这里没有把无限乘积的茎换成茎的乘积。

`KSActiveChart.moved` 先把实际取茎同构和原来的收缩经过坐标变换传下来，再接上这次收缩。`KSMaterial.activeLeft`、`KSMaterial.activeRight` 在两套实际正反向数据上得到常值、单对残差和两对残差三类 Koszul 模型。坐标变换保留全纯逆，微分来自实际残差。每个微分在所给点取值为零。

## 为何换一个表示也不能缩小某一列

`KSResidue.equal` 逐项检查同伦公式。微分后取值为零。先过微分、再过任意局部环线性映射，取值仍为零，这一步使用 `KSBlade.erases`。所以在同伦意义下经过另一复形的恒等映射，取值后仍是恒等。这使得另一复形每一项到对应剩余向量空间的半线性映射满射。其生成元的像生成这个向量空间。

`KSResidue.lift` 和 `KSResidue.reflect` 通过 K-投射性从导出范畴提升分裂箭头并反映出同伦等式。`KSLocalSize` 直接计算各项可用的指标和基数。`KSLocalOptimal.fromChart` 同时给出自由基、上下有界性和上述下界。

## 已证范围

表中为单侧实际茎复形的最小投射表示的秩。表中数字不计算上同调维数。非投射的上同调层本身不受这样的逐列下界限制。八曲面积上外积复形的逐项表示、整体几何层的识别、变形和代数性还需要另外的证明。

## 复核

在本目录运行

```console
python -B verify.py --packages /path/to/.lake/packages
```

依赖同级 Nine、KSFull、KSSpectral、KSMotion、KSEnergy、KSTorus、KSTheta、KSSigma、KSOuter、KSHeight、KSTower、KSTag、KSLocal、KSJoint、KSCover、KSCup、KSSheets、KSChainMaps、KSAtlas、KSPassage、KSActual、KSProduct、KSSummands 和 KSPoint。Lean 4.37.1，逐项 `-j1 --trust=0 -DwarningAsError=true` 重编 1331 个本地模块，检查 95 个声明的公理在标准三公理内，核验 154 条证明路径和本地导入闭包，最后 `leanchecker --fresh KSFullRanksAudit`。
