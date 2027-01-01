# 一元 Laurent 幂等与两张旋量标架的 Lean 核验范围

核验环境 Lean 4.37.1，mathlib 58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf。见 [RibbonAudit](./RibbonAudit.lean)、[证明项路径](./RIBBON-PATHS.txt)、[重编脚本](./ribbon-replay.py)、[原始日志](./RIBBON-VERIFIED.txt)。

在空临时目录用单线程、信任级别零、警告视为错误重编十四个本地模块，检查八十五个声明的公理依赖。只允许 propext、Classical.choice、Quot.sound。再从两条总声明逐一查其余八十三个声明的证明项或定义引用路径。本地全部模块重放及 leanchecker 的 --fresh 核验通过，十四份源及路径检查器哈希已对照。

**第一条总声明** [KSRibbon.certified_band](./RibbonAll.lean)，用于 [233](./233-band-one.md) 到 [235](./235-nodal-line.md)。在任意结合环中，正负一次形式 Laurent 幂等的五条系数关系已给出双向证明，见 [RibbonBand](./RibbonBand.lean)。检验了首项像保持及中项的幂等误差因子。对五条系数关系成立的任意三元组 $a,b,c$，令
$$
          X=ac+ca,\quad Y=bac+(1-b)ca,\quad P=a+b+c.
$$
已证明 $X,Y$ 交换、$Y^2=XY-X^3$，且二者保持 $P$ 的像。取任意交换标量环及其可逆参数 $t$、逆 $u$，原环为它的代数。检验了 $u a+b+t c$ 的不动子模与 235 式 (5) 在两列输入先乘 $P$ 后的不动子模之间有实际线性同构。可在 Laurent 标量下取 $t=T,u=T^{-1}$。中间的两向矩阵乘积见 [RibbonPair](./RibbonPair.lean)。

**第二条总声明** [KSRibbon.local_charts](./RibbonResult.lean)，用于 [237](./237-fixed-spin.md) 到 [238](./238-single-matrix.md)。输入为结合代数中满足 $D^2=0,\ DE+ED=\lambda I$ 的两元素，$\lambda=z(1-z)$，在交上给定 $\lambda$ 的逆，$t,u$ 互逆。此处 Lean 的 $E$ 对应手稿的 $K$，$z=(1-w)/2$。得到
$$
                 P=\lambda^{-1}DE,\qquad P^2=P,
                  \qquad X=\lambda I,\qquad Y=z\lambda I+(1-2z)DE .
$$
已证明对应二乘二大块矩阵有两张自由标架的全部乘积式，两个方向的过渡分别为 $1-P+t^2P$ 和 $1-P+u^2P$。另在 [RibbonScalars](./RibbonScalars.lean) 不用 $\lambda$ 的逆即证两边的四份分子分别被 $z$ 或 $1-z$ 整除，[RibbonFixed](./RibbonFixed.lean) 中再按所给另一枚因子的逆把各项写成常数乘 $I$ 与常数乘 $DE$ 之和。由此代入手稿中的标架公式，在主开部上只需本侧的一份单位。

**范围。** 这些声明处理结合环运算、线性同构、整除与标架过渡。几何上由外乘和收缩取得输入、$K_0$ 与负 K 理论、在两侧作和分解及 238 的**全局**矩阵分裂均不在此次形式化范围。只有任一局部标架并不能推出同时覆盖两侧的解。
