# 一张四次交替形式及其恢复能力

这是父目录 [内部四次类判据](../ONE-CLASS.md) 的线性代数实现。需要同版本的父目录源码。这里的“轴”指一族平方为非零标量、彼此反交换的线性算子。恢复目标是这些算子张成的子空间及其迹正交投影，读数由一张非退化交替形式和一张四次交替形式给出。

## 主声明

- [Frame.regular_packet](KSFinalInternal.lean) 从特征零域上任意秩至少四的非退化有序正交标架出发，在实际偶 Clifford 正则模上构造非零四次 `AlternatingMap`。它被整个 Spin 保持，对任意正交单位对生成的整个单位圆也保持。取任意基写出坐标后，它就是恢复投影所用的同一张四次数值表。
- [Forms.identifiable](KSFinalIdentify.lean) 允许输入的两族算子使用不同个数的生成元、不同的平方和不同的指标类型。当底层表示的维数大于四，同一组读数强制两族生成元个数相等、投影相等、子空间相等。[Forms.generated](KSFinalOmega.lean) 把投影构造在两份实际观测算子生成的子代数中。
- [Four.no_recovery](KSFinalFour.lean) 用两对有理四阶矩阵给出相同的读数和不同的子空间。这里排除任意从两份读数到子空间的单值函数。这是对无额外输入的恢复问题的反例。霍奇猜想和已知额外几何结构的可用性不由反例判定。
- [generator_rigid](KSFinalRigidity.lean) 证明若两个反交换方向及复结构的平方、两个平面对易式给定，所有重数空间上的复结构都被强制确定。
- [Family.resolve_odd](KSFinalOdd.lean) 处理奇数个生成元的情形。[Family.grade_projection](KSFinalGram.lean) 证明相同次数的迹提取公式，对奇维空间同样成立。[actProduct_alt](KSFinalActAlt.lean) 证明正则模上的全部校正外幂都来自一次算子的精确归一化交替积。

## 证明组织

1. [KSFinalFilter](KSFinalFilter.lean)、[KSFinalSpectrum](KSFinalSpectrum.lean)、[KSFinalProjector](KSFinalProjector.lean) 用联合符号分解计算残余谱。设表示空间维数为 $m$，生成元个数为 $d$。待取出的子空间上特征值为 $m+2d-4$，残余特征值在 $-2d,-2d+4,\ldots,2d$ 内。$m>4$ 时分离。
2. [KSFinalMask](KSFinalMask.lean) 至 [KSFinalOmega](KSFinalOmega.lean) 把上述谱计算与交替矩阵的四槽公式连接。实际观测先丢掉反自伴部分。证明包含对这一步的校核，不要求知道被丢弃部分的测量值。
3. [KSFinalEvenBasis](KSFinalEvenBasis.lean)、[KSFinalEvenTrace](KSFinalEvenTrace.lean)、[KSFinalNondeg](KSFinalNondeg.lean) 从实际 Clifford 基元证明迹在偶部的分离性。随后由 [KSFinalSkew](KSFinalSkew.lean) 至 [KSFinalRegular](KSFinalRegular.lean) 构造 $h=pq$ 的交替配对和相应矩阵。
4. [KSFinalInverse](KSFinalInverse.lean) 至 [KSFinalCoordinates](KSFinalCoordinates.lean) 证明四个向量上的值由逆配对给出，对正交标架的选择独立。保持修正向量和辅助配对不变时，这是一条完整的换标架公式。
5. [KSFinalAlternating](KSFinalAlternating.lean) 至 [KSFinalInternal](KSFinalInternal.lean) 证明交替性、旋群和全圆不变性、非零性及投影恢复。

## 核验与界限

在本目录运行

```sh
python verify.py --packages ../../Lean/.lake/packages
```

程序核对九份依赖提交，在临时空目录依次重编父目录 29 个模块与此处 33 个模块，全部用 Lean 4.37.1、`--trust=0 -j1 -DwarningAsError=true`。分别检查 226 和 194 个公开声明。单独编译 [PATHS.txt](PATHS.txt) 的观察器并验证 100 条定理路径。最后执行 `leanchecker --fresh KSFinalPowerCheck`，对整个导入闭包从空环境回放。[核验记录](verified.txt) 包含源码哈希。

线性代数之外，实周期与有理结构之间的基变换、上同调解释、群不变量的几何代数性、Zarhin 分类、Chern 类与稳定丛仍为纸面步骤。不包含外部 K3 曲面的代数对应或一般有理霍奇猜想的形式证明。
