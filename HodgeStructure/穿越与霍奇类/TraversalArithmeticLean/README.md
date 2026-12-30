# 四点符号恢复的算术部分 · Lean 4.37.1

本包与[奇素数幂四点覆盖](../PrimeFour/README.md)、[二次幂覆盖](../BinaryFour/README.md)配套。把四个指数按无序对 $\{b,-b\}$ 收集，给 $b$ 记 $+1$，给 $-b$ 记 $-1$。于是得到整数向量 $x$，重复项合并、相反项抵消，$\sum_i|x_i|\le4$。本包的两个取向端点直接把这类整数向量作为输入，因此同样适用于更短的表。没有把 Hodge 群、代数对应或 CM-HC 作为自设公理放进 Lean。

## 已证的两个端点

* [unsigned_odd](./TraversalArithmetic/Height.lean)。取奇数 $p>1$，$k>0$，$n=p^k$，$a_i$ 与 $p$ 互素且模 $n$ 至正负后两两不同。对每个不被 $p$ 整除的正整数 $t$，假设
$$
                2n f(t)=\sum_i x_i(2[a_it]_n-n),
                 \qquad 2n g(t)=\sum_i y_i(2[a_it]_n-n)
$$
为两组整数读数，$\sum|x_i|,\sum|y_i|\le4$，$|f(t)|=|g(t)|$。则 $n\le864$ 或 $f=g$ 或 $f=-g$。不需 $p$ 为素数，取素数时正是全部单位输入。小模数的统一排除另见[有限整数核查](../PrimeFour/audit_prime.py)，未将该脚本视作 Lean 证明。
* [unsigned_binary](./TraversalArithmetic/Binary.lean)。取 $n=2^{k+2}$，$a_i=[5^i]_n$，$0\le i<2^k$，给定同样的两个整数向量。对全部正奇数 $t$ 假设
$$
              nf(t)=\sum_i x_i([a_it]_n-n/2),
                 \qquad ng(t)=\sum_i y_i([a_it]_n-n/2).
$$
若绝对值相等且 $f$ 至少有一个零点，则 $f=g$ 或 $f=-g$。此处无剩余的有限范围。这是四个指数都为奇数时同一层的核心恢复。模数改变或两枚奇数时的分类仍见手证。

两个端点要求 $f,g$ 合乎上述整数等式。原四项表的计算由 $\sum e_j=0\bmod n$ 保证整性，$[(-a)t]_n=n-[at]_n$ 保证按正负号合并保持等式。二次幂的代表性和半区符号判别见 [Residues](./TraversalArithmetic/Residues.lean)。[Examples](./TraversalArithmetic/Examples.lean) 还用内核直接判定四种 $29$ 阶见证和 $16,25,27$ 阶的三种不同指数表见证。这里没有证明这些见证会造成几何猜想反例。

## 两个不需高阶工具的替代证明

1. [Dyadic](./TraversalArithmetic/Dyadic.lean) 的二元位移独立性不用多项式求逆。对 $A(j+2m)=A(j)+1$，将一份长度 $2m$ 的常值关系与它平移 $m$ 的版本相加，得到 $B(j)=A(j)+A(j+m)$ 上长度 $m$ 的关系。因 $B(j+m)=B(j)+1$，归纳迫使前半和后半对应系数相同。再代回同一个 $B$，第二次归纳就迫使所有系数为零。
2. [Additive](./TraversalArithmetic/Additive.lean) 到 [Incidence](./TraversalArithmetic/Incidence.lean) 的证明完全以有限差分代替傅里叶变换。取 $s_i=a_i^{-1}$、$v_i(x)=[a_ix]_n\bmod 2$，则 $v_i(x)+v_i(x-s_i)=1+\mathbf1_{x=0}$。将全部差分施于常值关系，可知某个指定大小奇偶性的子集都必须有同和的另一份子集，且两者同奇偶。

    给这些匹配写出指示向量差矩阵 $D$。若一个整数核向量 $u$ 没有零坐标，先把所有负坐标选进来。若其子集大小奇偶正确，就是全局唯一最低整数和。否则仅翻转绝对值最小的一项；同整数和的另一份也只能翻转一项，且模 $n$ 的和相同迫使两项指标相同，因为 $s_i$ 至正负后互异。两种情况都与配对矛盾。[Unpaired](./TraversalArithmetic/Unpaired.lean) 正式证明了这一点，因而不用考虑最小绝对值是否重合。

    [Minor](./TraversalArithmetic/Minor.lean) 用最大阶非零子式 $\Delta$ 及伴随矩阵制造整数矩阵 $U$ 满足 $DUD=\Delta D$。若整数向量 $x$ 提升模 $n$ 向量 $s$，则 $\Delta x-UDx$ 属于整数核，故有一项为零。每个 $s_i$ 都是单位，遂有 $n\mid\Delta$。这一论证对合数不需要把模 $n$ 当作域。

## 数值界和取向

[Gram](./TraversalArithmetic/Gram.lean) 以不需除法的正交投影证明整数 Hadamard 界。[Bounds](./TraversalArithmetic/Bounds.lean) 逐项补上行只有 $0,\pm1$、相同模二的满行和八阶时的行和偶数约束。[Odd](./TraversalArithmetic/Odd.lean) 得到任一 $m\ge2$ 项的全非零输入常值关系均须 $n^2\le m^m$，且 $m\le8$ 时 $n\le864$。[Reduction](./TraversalArithmetic/Reduction.lean) 再从奇素数幂的单位点推出所有非零点。

[Weight](./TraversalArithmetic/Weight.lean) 和 [Half](./TraversalArithmetic/Half.lean) 将逐项奇偶性提升为统一的有符号等式。若两份向量在一处共同为奇，$x+y$ 和 $x-y$ 至少有一个的绝对值和严格小于八。选中的向量 $z$ 全偶，测试值为奇数，故加权读数与 $\sum|z_i|$ 同余模四。两份原读数绝对值相同，迫所选读数是四倍半区尺度的整数倍，故 $\sum|z_i|\le4$。每个测试值绝对值又严格小于尺度，只能使所选读数恒零。全偶的剩余情形分别用奇模数或已知零点处理。

## 复核

核验入口是 [verify.py](./verify.py)。从术语卷的 Lean 环境取已有的固定依赖目录，命令为 `python verify.py --packages <.lake/packages 的路径>`。脚本固定 Lean 与 mathlib 版本和全部依赖提交，在本包内全新临时目录重编、审计公理、抽查证明项依赖，执行本地内核回放和 `leanchecker --fresh`。只有标准三公理可用。[PATHS.txt](./PATHS.txt) 只在重编后读取证明依赖，定理文件不引用它。

核查范围不包括小模数脚本、不同分歧阶的全部算术分类、几何上同调和外部论文。
