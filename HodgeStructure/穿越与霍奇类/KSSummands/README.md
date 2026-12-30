# 八曲面积上各支撑分支的导出投影、非零检验和相消

`KSJointCuts.all` 取积空间全纯函数模层的导出范畴。每个顶点先取 KSProduct 的总复形，再按既有支撑的连通分支分解。每一项都给出这一范畴中的包含与投影。

## 茎与总复形

`KSRealStalk.identify` 把层化前的茎与两个茎相对于积空间局部环的平衡积互相还原，`KSBoxAt.comparison` 再接层化同构。这里从每对截面代表缩到公共开集，验证两种标量关系。`KSMapBlock.complexIso` 在加性函子保相应余积时把逐项比较传到整个总复形，核对两个微分和符号。`KSBoxBlock.iso` 取实际全纯茎函子。没有假设外积函子在一般模上正合。

`KSLiftBezout` 使用在所有平移标号上同时成立的邻域，避开将无限乘积的茎与茎的乘积直接交换。支撑外的单位关系给出降一次算子。`KSLocalMove` 把这一邻域上的同伦传到整个茎复形。`KSOffKoszul`、`KSConeRows` 处理直和与乘积两种模型，`KSVanish` 处理外积和实际坐标变换。`KSGeometricLocus` 以支撑外可缩、支撑上有不可消掉的上同调为两个方向。正方向使用 KSProduct 中从一个固定因子的闭向量和剩余域检测同时还原另一因子全部态射的结论。

## 从几何分支得到真实直和因子

`KSAperture` 在开集之外要求截面的所有芽为零，得到模层的子层。`KSPartition` 对每个闭分支删去其余分支，将这些开集上的对象延零。直和到原复形的自然箭头在支撑上逐点只保留一个分量，在全部支撑之外上同调为零，因此是拟同构。`KSPieceMaps.resolution` 在导出范畴给出每个分支对应的正交幂等元和总和等于恒等的等式。

`KSPuncture.orthogonal` 验证各次不相交消失。用开集内延零替换源，用模去开集内延零的余核替换靶，两个替换分别是拟同构。于是可在导出范畴的分式表示上逐项利用支撑不交。`KSContact.hits` 反向验证已给定箭头在分支相交处的局部非零性足以保证相应直和分量非零。

`KSFragment.preserves` 对任意此类直和分解验证，分解后的二步乘积对全部中间分支求和，等于原乘积的相应分量。`KSJointCuts` 在 64 个总复形上分别验证 128 个同侧和 144 个混合方形。192 个原一次位置的分支分量按交集非空与否精确判定。所得 71,651,844 个分支因子非零，同一原顶点中的不同分支两两不同构。全体非空真闭合选择具有严格负权。

## 边界

以上仍属于全纯模层导出范畴。不同原顶点之间若支撑不同也能区分，但支撑相同的情况需要另外的不变量。还需要把每个复形和指定几何支撑层的移位识别，把箭头送到积分变换后的向量丛上，验证稳定性与代数性。这里的严格负权检验以已定义的分支图为对象。

## 复核

在本目录运行

```console
python -B verify.py --packages /path/to/.lake/packages
```

依赖同级 Nine、KSFull、KSSpectral、KSMotion、KSEnergy、KSTorus、KSTheta、KSSigma、KSOuter、KSHeight、KSTower、KSTag、KSLocal、KSJoint、KSCover、KSCup、KSSheets、KSChainMaps、KSAtlas、KSPassage、KSActual 和 KSProduct。Lean 4.37.1，逐项 `-j1 --trust=0 -DwarningAsError=true` 重编 1260 个本地模块，检查 303 个声明的公理在标准三公理内，核验 562 条证明路径和本地导入闭包，最后 `leanchecker --fresh KSFullSummandsAudit`。
