# 两个投影和一次上同调的固定来源

这组材料从一般有理霍奇猜想的正向存在性问题出发。先用总空间的两个投影，证明同一类沿两边不能任意重新出现。对变动覆盖，借助固定中间覆盖、平移和翻号消去新方向，剩余的低阶方向用实际代数循环处理。适用范围及限制见各页。这里没有解决任意光滑复射影簇的有理霍奇猜想。

| 文件 | 可核对的结论 |
|---|---|
| [01](./01-sweep.zh.md) | 高级差变分的一次类全部有限轨道恰来自最大固定中间覆盖。产生新方向的曲线覆盖同构类至多可数。 |
| [02](./02-elliptic.zh.md) | 模曲线变动覆盖及任意高的普通曲面 Kodaira–Spencer 核。 |
| [03](./03-dilation.zh.md) | 只缩放一个 Weierstrass 系数，任意底曲线上满足两条平方条件的全部自纤维积。 |
| [04](./04-ambient.zh.md) | 不限制两个空间维数的最低权公式，任意原簇的高次超平面族，以及两个完整来源自动相等的障碍。 |
| [05](./05-transfer.zh.md) | 用相对代数对应搬运真支撑。异维时需核算像的余维。 |
| [06](./06-translation.zh.md) | 预定曲线和函数后只平移一个参数，任意偶维原簇上完整霍奇类直和及代数性双向传递。 |
| [07](./07-independent.zh.md) | 任意多个奇维簇上的独立二重覆盖。在同一底曲线上取积后所有霍奇类均为环境拉回。 |
| [08](./08-powers.zh.md) | 多种高次分歧双覆盖的任意自纤维幂，含任意正属数超椭圆曲线。 |
| [09](./09-boundary.zh.md) | 同时普通二重点的射影吹起次序、局部几何纤维和边界代数循环。 |
| [10](./10-hankel-review.zh.md) | 主线双有限对应与 Hankel 最大秩的独立核查，外积矩阵代数和有理 Chow 投影。 |
| [11](./11-paths.zh.md) | 同一条对应的预定有限长度光滑不可约链、横截闭路及真实整数矩。 |

## Lean 的确切边界

[独立包 SweepProof](./SweepProof/) 核验一次群上同调的双向计算。设 $F$ 是参数纤维基本群，$G$ 是总空间基本群，$B$ 是另一投影的底基本群。计入基点路径，$i:F\to G$ 是交叉模，允许纤维群到总空间有核。$r:G\to B$ 是满射。$V$ 的 $G$ 作用经 $r$，$F$ 在 $V$ 上无不变量。另一投影纤维的一次同调有两份纯商，每份至多两个相邻 Hodge 首指标。允许权扩张不分裂。

* [SweepExtend](./SweepProof/SweepExtend.lean) 和 [SweepDescend](./SweepProof/SweepDescend.lean) 从平移相差余边界构造唯一的一次余圈，并沿第二个核下降。
* [SweepWidth](./SweepProof/SweepWidth.lean) 和 [SweepLayers](./SweepProof/SweepLayers.lean) 把分次间距与不可约性用于第二个核。只用商的线性截面，未假定等变截面。
* [SweepClasses](./SweepProof/SweepClasses.lean) 的 `Sweep.bijection` 是真正模去余边界后的双射。这里自定义了一次非齐次余圈和余边界商，未核对到 mathlib 的同调函子接口。
* [SweepSign](./SweepProof/SweepSign.lean) 的 `Sweep.antiPathVanishes` 允许翻号改变基点，底上的作用经共轭而非字面相等。未逆二时分别证明了两倍消失。

`StableParts` 是 Deligne 固定部分结论在齐次映射上的输入。`Evaluation` 是第二个核的等变加法映射由纤维一次同调上的线性映射读出的输入。几何上的基本群、Hodge 模块、Leray、固定部分及真实循环均在手证侧，不属于该 Lean 包。核验没有自设公理。可在包内运行 `python verify.py --packages <固定版本的 .lake/packages>`。本次单线程 Lean 4.37.1 使用 `--trust=0 -DwarningAsError=true`，7 个本地模块，33 条定理公理审计，48 对依赖路径，局部重放与 `leanchecker --fresh SweepAudit` 均已通过，详见[记录](./SweepProof/AUDIT.txt)。这不构成上述几何结论的端到端形式化。
