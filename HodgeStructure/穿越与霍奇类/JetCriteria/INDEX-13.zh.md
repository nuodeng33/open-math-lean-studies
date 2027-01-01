# 先选若干份独立输入，再保留一个未知的原簇

## 三项结论及其界线

1. [第 149 份](./149-linear-support.zh.md) 对一张 $n\ge3$ 维指定族中很一般的四次覆盖 $Y$ 的任意光滑射影模型，手证 $\operatorname{Hdg}^p(Y^r)\subset N^{\lceil p/(n-1)\rceil}$。独立使用多张不同的覆盖时，[第 147 份](./147-many-supports.zh.md)更在每张出现的正次位置同时给出真闭支撑。这里尚无由一般的 $N^1$ 直接推到全部 $N^p$ 的步骤。
2. [第 159 份](./159-fourfold-all.zh.md) 对四维时一张具体光滑模型给出全部自积的完整有理霍奇猜想手证。使用属五三重覆盖变化的很一般位置，允许固定为第 156 份指定的椭圆底。证据包括一份有限域精确计算，未将计算称为几何定理的 Lean 形式化。
3. [第 161 份](./161-generic-Chow.zh.md) 给出原四次覆盖在所有扩域上的实际零循环分裂，不需要很一般条件。[第 164 份](./164-all-powers.zh.md) 另造两个 theta 平移作分支的光滑双覆盖模型，曲线和两个点很一般时，各维数均得到所有自积的完整有理霍奇猜想。

## 导航

| 笔记 | 作用 |
|---|---|
| [146](./146-uniform-table.zh.md) | 先选固定表，任意后选 $X$ 至多占用多少行 |
| [147](./147-many-supports.zh.md) | 依次只消去一行，保留其余各行，最后取交 |
| [148](./148-cost-per-slot.zh.md) | 余项最多吸收的标准辛表示位置数 |
| [149](./149-linear-support.zh.md) | 单张任意多份的支撑线性下界 |
| [150](./150-genus-five.zh.md) | 移动分歧值，排除额外铅笔和 Petri 核 |
| [151](./151-fourfold-centre.zh.md) | 两条坏余类曲线、四个交点 |
| [152](./152-three-axes.zh.md) | 局部两次带参数 Morse 引理，得出 $uv=yab$ |
| [153](./153-fourfold-sources.zh.md) | 指定光滑模型，三维分量只须额外一次来源 |
| [154](./154-fourfold-powers.zh.md) | 先得前三幂完整及所有幂余维五 |
| [155](./155-last-curves.zh.md) | 剩余来源限于固定椭圆底和一张平面五次曲线 |
| [156](./156-quintic-sample.zh.md) | 有理参数及其特征三良约化 |
| [157](./157-seven-pairs.zh.md) | 点数、七对根的乘法独立性及 Deligne 单向包含 |
| [158](./158-max-rank.zh.md) | 由满秩根空间算出所有幂只需除子 |
| [159](./159-fourfold-all.zh.md) | 合并得到上述四维族的所有幂 |
| [160](./160-prym-projector.zh.md) | Poincaré 线丛多线性展开给出真实 Chow 投影 |
| [161](./161-generic-Chow.zh.md) | 四张表、六个二元子集与任意域上的零循环 |
| [162](./162-two-branch-points.zh.md) | 两个 theta 平移的共同例外项 |
| [163](./163-no-error.zh.md) | 双覆盖的完整 Chow 分裂 |
| [164](./164-all-powers.zh.md) | 取两点相遇圈，固定原曲线仍得到全辛单值 |

## 核验边界

[quintic_check.py](./quintic_check.py) 直接从四个系数及椭圆方程求二次关系，算出判别曲线、光滑性、有限域点数及三个无重分解型。仅依赖 Python 标准库。第 157 份中的数值由此得到。

[BannerProof](./BannerProof/AUDIT.txt) 以 Lean 4.37.1 单线程、零信任重编九个模块，二十六条声明通过标准三公理子集审计，核查十六条依赖路径、逐模块回放及 fresh 总入口回放。峰值提交内存 2983 MiB。

* [BannerBudget](./BannerProof/BannerBudget.lean) 核验第 149 份数值消去。
* [BannerPairs](./BannerProof/BannerPairs.lean)、[BannerFlip](./BannerProof/BannerFlip.lean)、[BannerRank](./BannerProof/BannerRank.lean) 从传递性、一点稳定子传递、一次双换等输入推出任意双换可固定附加二次字符，再从两两关系消去全部坐标。
* [BannerCount](./BannerProof/BannerCount.lean) 从给定点数和 Newton 等式恢复前六个系数。[BannerPoly](./BannerProof/BannerPoly.lean) 核对降次恒等式和三个坐标乘积。[BannerNode](./BannerProof/BannerNode.lean) 检查小铅笔、秩二丛次数和三轴局部代数等步骤。
* [BannerDeck](./BannerProof/BannerDeck.lean) 从不变误差和归一化配对关系推出反号 Chow 分裂所用的环恒等式。

这里没有把有限域上六次枚举、代数几何、Hodge 理论或完整猜想列为 Lean 通过。
