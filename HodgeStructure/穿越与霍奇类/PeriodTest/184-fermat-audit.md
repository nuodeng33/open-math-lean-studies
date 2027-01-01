# 原层整关系下的公共分母，Lean 中的证明路线

[FermatWord](./FermatWord/) 形式化 [180](./180-fermat-bound.md) 中最核心的统一有界断言。以下分清它和数值算法、代数循环的范围。主入口是 [FermatWordRelation](./FermatWord/FermatWordRelation.lean) 的 FermatWord.reduced_bound。

## 一　命题原样读法

对每个有限位置类型 $I$，存在一个正整数 $D$，对每个正整数 $d$，设 $a:I\to\mathbb Z/d$，每枚 $a_i\ne0$。令 $\operatorname{val}$ 为标准非负代表。若
$$
     2\sum_i ((k\operatorname{val}(a_i))\bmod d)=|I|d
                       \quad\text{对全部 }\gcd(k,d)=1
$$
且没有非空子字在原层可消，则
$$
       \operatorname{lcm}_{i\in I}\operatorname{ord}(a_i)\mid D .
$$
取 $I=\operatorname{Fin} N$ 即得长度表述，允许任意重复字母、任意复合 $d$。程序中的 Words 是 $\mathbb Z/d$ 各点上的整数函数，非零 $a$ 的 atomAt 为其单点示性函数。因此是整数重数的直接编码，所有实际生成元在零字母处都为零。standard 用相反对、非零自对偶单字以及 $p\operatorname{ord}(a)\mid d$ 时的素数原像关系作加法子群闭包。Deleted 允许选取任何非空位置子集，包含整字。

Lean 证明走两处与 180 略有区别的等价路线。

## 二　按分母分解的权重

给任意交换群上的函数 $f$，假定满足各项原层分布关系。令
$$
   (L_m f)(a)=\sum_{mb=a} f(b)
$$
其中 $b$ 在 $\mathbb Z/d$ 上取值。以真因子递归定义 $w_s$，使
$$
                     f=\sum_{s\mid m} L_{m/s} w_s
                                           \qquad(m\ge1).
$$

若 $a\ne0$ 且素数 $p$ 同除 $s,d,\operatorname{val}(a)$，则 $w_s(a)=0$。对 $s$ 强归纳，使用 $f(a)=L_p f(a)$，后者按 $s/p$ 的因子展开。相减后，那些是 $s$ 的真因子却不整除 $s/p$ 的项，均含 $p$，余商不含 $p$，正好可用归纳消去。参见 [权重](./FermatWord/FermatWordWeights.lean)。

若三者没有公共素因子，则可取代表 $u\equiv a\bmod d$ 与 $s$ 互素，见 [提升](./FermatWord/FermatWordLift.lean)。此时在 $t=u/(sd)$ 检验一项 $mt=x/d\bmod1$ 等价于
$$
                       s\mid m,\qquad (m/s)a=x\bmod d .
$$
在所有 $s,a$ 上按 $w_s(a)$ 加权，上一条因子恒等式就把全部有符号跳点化回有符号原层字母和。取值群选成标准关系商群本身，故保留整关系。沿一条直线的左右小量检验在 [Cross](./FermatWord/FermatWordCross.lean)、[Hit](./FermatWord/FermatWordHit.lean) 及 [Line](./FermatWord/FermatWordLine.lean)。实际只须动一枚非恒参数，此时非零斜率行组成一份非空可消子字。

## 三　峰函数平移与降维

[Ramanujan](./FermatWord/FermatWordRamanujan.lean) 与 [Phase](./FermatWord/FermatWordPhase.lean) 直接由单位筛及莫比乌斯恒等式证明，对分母为 $m\mid D'$ 的有理数 $a$，
$$
   \varphi(m)\sum_{u\in U_{D'}}\exp(2\pi i u a)
                       = \varphi(D')\mu(m),\qquad m\le 2\varphi(m)^2.
$$
升到 $D'$ 用单位群的满射。下层用 $e\mid m$ 做莫比乌斯展开，求和范围内的 $e$ 倍数在加 $e$ 下不变，$e<m$ 的项遂由非平凡特征消掉。

在仿射图 $c+Vy$ 上，$c$ 有理，$V$ 整。若图上有不平衡见证 $b$，取峰函数
$$
              P(z)=\prod_i\frac{1+\cos(2\pi(z_i-b_i))}{2} .
$$
在平衡闭集上它至多 $r<1$，取 $r<\rho<1$。由紧性，有限多个平移 $Vt$ 足使图上每一点在某次平移后达到 $P>\rho$。若 $q$ 清除 $c$ 的分母，$D'=dq$，则对于图上的平衡原层输入，所有 $u\equiv1\bmod q$ 的单位倍仍模一在图内。它们占全部单位的 $1/\varphi(q)$。故对某个足够大的 $L$，按 $u$ 平均，下式有严格正的统一下界，
$$
          \sum_t\left(P(uz+Vt)^L-P(uz)^L\right).
$$
展开为三角多项式。凡 $hV=0$ 的频率 $h$ 全部消失。若余下的 $h\cdot z$ 的分母都充分大，前述单位和上界给出矛盾。见 [Gain](./FermatWord/FermatWordGain.lean)、[Freq](./FermatWord/FermatWordFreq.lean)、[Test](./FermatWord/FermatWordTest.lean)。

$z_i$ 选在 $[0,1)$ 中，因此分母有界的 $h\cdot z$ 只有有限多份可能值。选 $hV$ 非零的一列，以此线性等式消掉该列，再把其它变量按这一非零整系数缩放，使新系数矩阵维持整值。活跃列数严格减少。若没有违反平衡的见证，上一节的直线结论已给非空可消子字。于是 [Finite](./FermatWord/FermatWordFinite.lean) 得到所有无可消子字的输入作为实坐标表只落在有限集中，[Uniform](./FermatWord/FermatWordUniform.lean) 和主入口得公共分母。

## 四　验证范围

[核验器](./FermatWord/verify.py) 固定 Lean 4.37.1 和 mathlib 等九份依赖的提交。已有相应的已编译依赖时，运行 Python 的 verify.py，并以 --packages 指定其 .lake/packages 目录。它在新的临时目录用 --trust=0 -j1 -DwarningAsError=true 重编全部 21 个本地模块。逐项公理审计通过的 146 份声明至多依赖 propext、Classical.choice、Quot.sound。主定理的证明项追踪到其余 145 份声明，[路径检查程序](./FermatWord/PATHS.txt) 与 [核验记录](./FermatWord/AUDIT.txt) 可查。21 份本地模块逐一内核重放及 leanchecker --fresh FermatWordAudit 通过。该次本地核验的进程组峰值提交量为 4032 MiB。此结论以给定的工具链及依赖为底。

这完成从原层整关系与所有单位平衡到公共分母**存在**的形式化。紧性选择的各常数没有在 Lean 中展开为可执行数表。180 中有效搜索的证明、按子字消去的剩余处理、[181](./181-fermat-geometric.md) 中以实际代数对应从有限层传回各层的论证仍属手证。命题没有断言固定长度下所有剩余字都可消，更没有给出这些剩余字所需的全部代数循环。
