# 二幂阶的活动标号、整数配平及有限权表的内核核验

[二幂阶曲线](./30-powers-two.md)中，判别某个二维块是否同时出现两类一次型别，形式上只读取一个比特。那页第二至三节用两种多项式论证证明，全部共轭的比特足以对齐实圆权，且不同阶的整权配平可以逐层拆开。[Dyadic](./Dyadic/) 给出不用圆分多项式不可约性或多项式赋值的另一套证明。所有自然数阶的结论都在 Lean 中量化，没有给阶数上界。

## 一　为什么只看一个比特就足够

令 $d=2^k$，$w(n+d)=1-w(n)$。在 $\mathbb F_2$ 上若 $a_0,\ldots,a_{d-1}$ 满足
$$
                   \sum_{i=0}^{d-1} a_iw(n+i)=c
                    \qquad(\text{全部 }n),
$$
则 $a_i$ 全零。$d=1$ 直接。令 $d=2h$，把等式和右移 $h$ 后的等式相加。令 $v(n)=w(n)+w(n+h)$，则 $v(n+h)=1-v(n)$。两半折回后 $a_i+a_{i+h}$ 在 $v$ 的前 $h$ 个平移上给出常数。归纳得 $a_i=a_{i+h}$。再把原等式的两半合并，$a_i$ 本身在 $v$ 上给出常数，归纳结束。见 [independent](./Dyadic/DyadicBit.lean)。

因此 $c+w(n+i)+w(n+j)$，$0\le i<j<d$，唯一确定 $(i,j,c)$。它右移 $d$ 不变，右移 $h$ 不能不变，否则 $v(n+i)=v(n+j)$，这跟上一段对长度 $h$ 的判别及半周互补矛盾。于是比较两个不同二幂阶时，较大阶的半周会被较小阶误判为周期，这不可能。见 [edgeUnique、nonperiod](./Dyadic/DyadicEdges.lean) 和 [unique](./Dyadic/DyadicScale.lean)。

令 $N=2^{r+4}$，$d=N/8$，$m=N/2$。$3^d\equiv1+m\bmod N$，每个奇数模 $m$ 都等于某个 $\pm3^i$，$i<d$。这两件事同时用逐次平方和模数提升证明。[SignedOrbit](./Dyadic/SignedOrbit.lean) 将整数标号化为带偏移的平移序列。[AlignedPairs](./Dyadic/AlignedPairs.lean) 证明恢复相同的无向标号及相对符号后，整数和只能整体相同或整体相反。

在 [CyclotomicRows](./Dyadic/CyclotomicRows.lean) 中，$\mathrm{row}(r,a,u,k)$ 直接相加 $ak,(m-1)ak,uak,(m-1)uak$ 模 $N$ 的最小非负代表。$u$ 为奇数且模 $m$ 不等于 $\pm1$。定理 **both** 证明既有和等于 $2N$ 的奇数测试，也有不等于的测试。定理 **matching** 证明若两种参数在每个奇数测试上是否恰好为 $2N$ 的答案相同，则阶数相同，且两列逐项相同或逐项加成 $4N$。公式 $(m-1)ua\equiv (m-u)a$ 由 $u$ 奇直接得到。型别解释仍须调用曲线上的分歧公式。

## 二　所有阶的整权配平

对整数序列仍设 $w(n+d)=1-w(n)$。若前 $d$ 个 $1-2w$ 平移有一组整数系数给出零，则对 $w$ 的同组线性组合为常数。模二套用第一节，所有系数为偶数。逐次除二得到每个系数被二的任意幂整除，故为零。不同阶混合时，右移最高阶的 $d$ 步，低阶部分保持不变，最高阶翻号，逐层消去。见 [DyadicInteger](./Dyadic/DyadicInteger.lean)。

[AllScales](./Dyadic/AllScales.lean) 的 **balance** 从任意有限指标集、任意阶数及奇标号、任意有符号整数系数开始。若每个奇数测试上的带权和为零，则存在每个标号规范化到 $3^i$ 的符号，每个阶每个 $i$ 上的有符号系数和分别为零。有限指标上的阶上界只须取其中最大整数再加一。

## 三　附带核验与边界

[EvenRows](./Dyadic/EvenRows.lean) 的 **sourceCounts** 检查[偶数阶交叉](./25-even.md)的四点与三点余数和，对任何 $m\ge2$ 及 $0<k<2m$ 的奇数 $k\ne m$ 成立。[MarkTables](./Dyadic/MarkTables.lean) 检查[十五次](./24-fifteen.md)和[十六次](./26-sixteen.md)的余数重标、互补、行列式型别、低阶表及[有理型](./28-hermitian.md)中若干整数算式。类数结论、局部化格及曲线上的对应都没有在这些有限表中证明。

本次 [核验记录](./Dyadic/AUDIT.txt) 使用 Lean 4.37.1，重新编译 12 个本地模块，启用零信任和警告视为错误，单线程。85 条定理的公理集合均包含于 propext、Classical.choice、Quot.sound。另有 79 条[证明项依赖路径](./Dyadic/PATHS.txt)直接读取依赖常量并逐条检查。在同一临时目录先逐模块重放，再由 leanchecker 对 DyadicAudit 启动 fresh 重放，均通过。[核验脚本](./Dyadic/verify.py) 接受指向匹配依赖版本目录的 --packages 参数。

这次形式化覆盖所列整数、有限体和标号命题。曲线周期、实际代数对应、霍奇群和支撑仍是研究手证。整个几何结论没有完成端到端形式化。
