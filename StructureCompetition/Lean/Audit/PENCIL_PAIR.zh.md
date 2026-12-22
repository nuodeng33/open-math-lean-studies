# 第十章双读出障碍　次数、归一化与四门空间恢复

原稿为 `084c682fdabdd61b3dacb44b6bfecb195a22f322:MultiplicationBudget/general-degree/PAIR-OBSTRUCTION.md`，本批对应第 1 节、第 4 节式 (7a) 和第 5 节关于实际发生对的行约束。命名空间 `StructureCompetition.PencilSelection`。

## 先限制两个读出，再取极限

`Joint24` 只对两个最终多项式分别施加 24 次上限。它要求存在一个 `Program initial 6 V`，两个读出同时属于 \(V\)。前四门与后两门的输入均可任取先前空间里的读出，所有中间乘积在完整实多项式环上计算。`rho24` 在两份 65 维实系数空间的最大距离上取到 `jointImage` 的距离。`rho24_eq` 证明它就是对真实六门程序取下确界，每个程序的代价为两个目标各自到同一 \(V\cap\Pi_{24}\) 的距离的最大值。65 维窗口对这里的读出只作等距补零。`rho24_zero_iff` 在目标次数至多 24 时把零距离和逐系数逼近等同。

`IndependentMod.normalize` 对 \(W=V+\langle F,G\rangle\) 中任意模旧空间独立的两项，从它们的固定系数矩阵得到变换，同时逼近 \(F+v,G+w\)，其中 \(v,w\in V\) 固定。矩阵不随程序变化。`positive_pair_of_centered` 将所有独立对的正距离问题化归到这些旧平移的中心化序列。该引理把排除这类序列作为待证前提。

## 原始六门程序的全部高次情形

`pair_trace` 从任意共同程序提取 `SixPair`。两个实际读出在 24、20 行的行列式非零，先前四门的次数至多 16，故两个实际末门和读出之间的系数矩阵可逆。`pair_change` 将这一事实写成模前缀的空间相等，`pair_upper` 反向限制两个实际乘积也至多 24 次，`pair_lower` 给两者至少 20 次且至少一个达到 24 次。这直接推出第四门最大次数至少 10。

`fast_four`、`FastFour.pattern` 和 `FastFour.product` 从严格增大的四次最大值推出所有可用的加法组合。第二门峰值为 3 或 4，第三门为 5、6 或 8，第四门为 10、12 或 16。第三门达到 8 必须有第二门 4。第五门只可能为 \(20=10+10,12+8,16+4\) 或 \(24=12+12,16+8\)。`SixPair.dependence` 表明第六门若确实依赖第五门，则为 \(20+4\)，另一因子属于第二空间。乘以常量不能给出独立方向。

对两门均为 24 次的情形，若第四峰值为 12，两项模同一个平方列的余项次数至多 \(12+\) 第三峰值，故 `SixPair.third_eight` 强制第三峰值为 8。若第四峰值为 16，模同一十六乘八列后余项次数至多 20。`SixPair.strip`、`SixPair.drop` 和 `reduced_pair` 证明消去首行 24 后实际第二读出次数恰为 20，未截断 21、22、23 三行。

`JointLimit.standard` 对任意趋于首一标准对的序列完成上述归一化。`Program.translate` 逐门平移整个程序，`CoeffLimit.translate` 以有限 Hasse 导数和处理平移趋近。`JointLimit.centered` 用 \(-F_{23}/24\) 的共同平移把第一读出中心化，并保留两个极限。`SixPair.center` 在第四峰值 12 或 16 时证明第二读出的 19 行也为零，`FastFour.second_eq` 得到第二空间为 \(\langle 1,X,X^2,X^4\rangle\)。证明没有指定四次操作数的二次或一次系数。第四峰值为 10 时没有附加中心化结论。

## 只从十行恢复原空间

将八次元和十二次元依次按第二空间及彼此消元。`Prefix.reduced` 针对弱前缀，`SixPair.twelve_basis` 针对十二峰的直接两乘积竞争程序，分别取得同形的约化基
\[
 H_*=X^8+uX^6+vX^5+wX^3,\qquad
 T_*=X^{12}+sX^{10}+tX^9+kX^7+aX^6+bX^5+cX^3 .
\]
`ReducedBasis.shape` 证明首一 \(F,G\) 模 16 次且第 15 行为零的项后分别为 \(T_*^2+jT_*H_*\)、\(T_*H_*\)。`ReducedBasis.read_ten` 用反序多项式相乘核对十行，`TenRows.decode` 实施
\[
\begin{aligned}
 s&=F_{22}/2,& t&=F_{21}/2,& k&=(F_{19}-2st)/2,& j&=F_{20}-s^2,\\
 u&=G_{18}-s,& v&=G_{17}-t,& w&=G_{15}-k-sv-tu,\\
 2a&=F_{18}-t^2-j(s+u),&2b&=F_{17}-2sk-j(t+v),\\
 2c&=F_{15}-2sb-2ta-j(k+w+sv+tu).
\end{aligned}
\]
`BasisData.decode_encode` 与 `TenRows.encode_decode` 给出双向多项式逆。`recovered_weak`、`recovered_shift`、`SixPair.recovery` 在原弱空间、加旧读出及上因子加下因子倍数后、十二峰直接程序三种情形都恢复实际空间，未要求 \(h\ne0\)。这与原稿式 (7) 恢复特定 \(H,L\) 代表是不同结论。

`recovery_limits` 和 `ordinary_forces_closure` 说明，若逼近标准弱对的序列最终来自中心化十二峰直接程序，两条收敛读出和四门的六条基向量进入同一列六门投影的子列极限。六门最多八维，故整个八维目标空间属于 `grass (programs 6)`。无需另假定原始操作数或展开系数有界。

本批未把该普通情形的矛盾直接推广为所有程序的正距离。尚须排除十峰、十二峰串联、十六峰直接和十六峰串联历史，结合指定弱解的全空间障碍，并验证实际数值盒。第 5–6 节的七乘法距离比较另计。

## 作者核验

新增 28 个模块为 `AlignedRows AlignedStrip BasisExistence BasisRecovery CenteredPair EarlyRows HighPivots HighStrip PairAlign PairDistance PairHeads PairIndependence PairLimit PairNormalization PairTranslation PeakPatterns Peaks PrefixCenter RecoveredClosure RecoveredSpace RecoveryLimit RecoveryRows ReducedBasis ReducedPair SerialPair SixPair SquareStrip TenRows`。沿用 [解析选择](PENCIL_ANALYTIC.zh.md) 的相对路径清单格式，本批摘要 `d467364000eb5e34ec05f56d374bb316ab39ef4c0e53199fb30bfb7b35f422d7`，与上一批合并 118 项为 `465bb984c48e80f8de376445e8ba68d67a70721ccfb938cbbb60fead4cad984e`。三个入口为 `Sixth`、`FiniteCover`、`RecoveredClosure`。

沿用上一批的固定 Lean 4.37.1 和 Mathlib。在两个新目录先后核对上游源码、复用前次 90 和 102 项重建制品，新增 12 及 16 项分别以 `--trust=0 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false` 单线程重编并逐项加锁 `leanchecker -v` 重放。新增 174 条具名证明，三入口合计 783 条逐一 `#print axioms`，全导入共 2,240 个互异常量、1,436 个定理条目。逐常量 `collectAxioms` 与打印一致，只用 `propext`、`Classical.choice`、`Quot.sound` 的子集。本批未重编已经核验的未变底层制品。独立审查另计。
