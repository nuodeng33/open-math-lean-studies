# Mosaic 的两个 Lean 入口及其证明范围

[329](./329-diagonal-blocks.md) 与 [331](./331-all-product-ends.md) 的有限线性计算。Lean 4.37.1，依赖锁定见 [mosaic-replay.py](./mosaic-replay.py)，[公理表](./MosaicAudit.lean)、[证明项路径](./MOSAIC-PATHS.txt)、[实跑记录](./MOSAIC-VERIFIED.txt)。八模块单线程、信任级别零、警告作错重编。十六个定理的公理均在 propext、Classical.choice、Quot.sound 内。由下述两个端点至其余十四个定理均有实际证明项路径，八模块局部内核与 leanchecker --fresh 全过，八份源码和路径检查器的九份 SHA-256 已读回核对。

## 一　从重数迹到矩阵逐项相等

[MosaicBound.lean](./MosaicBound.lean) 的 KSMosaic.equation 以任意特征零域上的障碍向量空间、有限个具体求和项为输入。其条件是这些项的重数迹合计为 $n z$，结论是按相应矩阵逐项相乘求和后恰得 $z I_n$。以下各式在 [MosaicNormalize](./MosaicNormalize.lean) 中作为数值与证明同时携带，故在结论的证明项中确有使用。

* [矩阵单位](./MosaicColour.lean) 逐端给 $a b$ 种颜色正好扫满一次时两侧的矩阵平方和。公共标量 $1/f$ 可分摊到两向，未在形式域上要求平方根。
* 在图与乘积之间，用[字符和](./MosaicCharacter.lean)、[对偶表](./MosaicFrame.lean)及[实际矩阵](./MosaicStar.lean)作 329 第三节紧框架的另一种代数计算。给 $r$ 枚互异、非零的 $d$ 次单位根 $u_i$，正向列用 $u_i^j$，反向行用其逆除以 $r$。每枚内积为一，所有外积和为 $(d/r)I_r$。再张单位阵并放入重数倒数，得到所用两向矩阵恒等式。这里检查的是对偶矩阵版本。若要求实转置，329 的实正余弦版本仍为手证。

## 二　两枚尺度用一份标号

[MosaicCode.lean](./MosaicCode.lean) 的 KSMosaic.paired_scales 接收一个置换及其令标号反号的等式。若每份标号的两枚尺度 $a_i,b_i$ 满足 $a_i u_i=b_i v_i=m\ne0$ 且 $u_i+v_i$ 恒定，证明所有标号按 $1/a_i$ 和 $1/b_i$ 作用在同一向量上的加权和为零。这一层允许向量本身是任意矩阵值。331 里可取按检测到非零的一个二进坐标翻转的置换。

本包未形式化 325 的两个稀疏矩阵秩、实际相交、Ext 群或平移群的轨道选择，也未形式化 331 的局部 Koszul 读数沿等源的比例。这些仍分别是有限计算和手证。没有证明全部不同支撑之间的方程或霍奇猜想。
