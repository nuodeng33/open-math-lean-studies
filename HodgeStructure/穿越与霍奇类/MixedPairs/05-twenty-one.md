# 二十一个二次槽的混合行列式，如何精确修正模二项

沿用[第一份](./01-scope.md)，$a+b=21$。编号从一到二十一，记
$$
                 k_i=1\ \text{在行位置},\qquad
                 k_i=s\ \text{在列位置} .
$$
每个位置写自己的 $e_i,f_i,h_i,t_i$，所以 $h_i=e_i+d_i f_i,\ t_i=e_i-d_i f_i$，其中行的 $d_i=s^2d$，列的 $d_i=d$。取 R 的有向整基，记其二十阶体积张量为 $V_R$，按置换号交替求和，不除阶乘。令
$$
                 T=\sum_i (-1)^{i-1} k_i t_i (V_R)_{\widehat i}.   \tag{1}
$$
帽表示省去该位置，余下按原顺序放置。由 $\iota(t)=st'$ 及 $\iota|_R=1$，T 是霍奇类。若有行位置，T 在完整整格中本原，因为在一个行位置取 e，其余二十个位置依次读给定 R 基，便得 $\pm1$。若全是列，则 T 是低次数曲面纯体积的 s 倍。

以下给出 $P\in A_{\rm sat}$ 使 $P\equiv T\bmod 2$。不能先对有理行列式清分母再只用奇数 s 的论证。

## 一　s 为奇数时

在位置 i 放 $h_i$，其余各位置取全部完全匹配的和，同种位置用 $\delta$ 或 $\delta'$，不同种用 $\varphi$。再对 i 求和即得 P。因为模二时所有 $k_i$ 都为一，$h_i=t_i$，三种普通配对均是同一枚偶单模格的逆交型，故[第三份的模二顶次匹配公式](../MixedSingle/03-volume.md)直接给出结论。

## 二　s 为偶数时的两批整修正

取行、列内部的任意两份部分匹配 M、N，剩余的行集合为 J，列集合为 K。用 $\delta_M,\delta'_N$ 表示对应内部配对乘积。所有未配的集合在使用行列式时都按原标号排序。取
$$
\begin{aligned}
 P_0&=\sum_{|J|=|K|+1}\delta_M\delta'_N\,E_{|K|}(J,K),\\
 P_1&=\sum_{|K|=|J|+1,\ |J|\ge1}
               \delta_M\delta'_N\sum_{k\in K}
                          h'_k D_{|J|}(J,K\setminus\{k\}),\\
 P&=P_0+P_1 .
\end{aligned}                                                       \tag{2}
$$
这里每一求和都是对满足条件的 M、N。由[第一份](./01-scope.md)，各项都是整霍奇类。

**核对模二。** 只在余下的本节里用 $\mathbb F_2$。把每个位置的 R 都看成同一份 R。令 Q 表任意两个位置间的 $q_R$。引入四份位置向量。$e_A,f_A$ 在行位置上取相应 $e,f$，在列位置上为零。$e_B,f_B$ 在列位置上取相应 $e',f'$，在行位置上为零。这些字母只在本节中指位置类型。令
$$
           U=e_A\wedge f_A,\qquad U'=e_B\wedge f_B,\qquad
                            K_0=Q+U+U'.
$$
故 $K_0$ 在两行、两列、交叉位置上依次给 $\delta,\delta',q_R$。

每份外积都按所有保持各内部顺序的位置分拆求和。在特征二中符号省略。写 $\operatorname{Pf}_{2j}(K_0)$ 为给定 $2j$ 个位置上全部完全匹配的乘积之和，每一份只计一次。特别不能在特征二中将其写成一个外幂再除以 $j!$。有
$$
 \operatorname{Pf}_{2j}(K_0)=\operatorname{Pf}_{2j}(Q)
       +(U+U')\wedge\operatorname{Pf}_{2j-2}(Q)
       + U\wedge U'\wedge\operatorname{Pf}_{2j-4}(Q) .             \tag{3}
$$
负下标取零，零下标取一。确实按每条边选哪一项展开，再按所占的位置集合分组。U 与 $U'$ 都是可分解交替二张量，四个或更多位置上的完全匹配和为零。这可由输入都只在二维空间内而相应多线性型交替得到。故各自至多用一次。

按[第一份式 (2)](./01-scope.md)，模二时 $G=Q$，每份 $E_q$ 贡献一枚行位置 $e_A$ 及 q 条跨位置 Q 边。内部配对由 M、N 给出，因此
$$
     P_0=e_A\wedge \operatorname{Pf}_{20}(K_0)
          =e_A\wedge\operatorname{Pf}_{20}(Q)
               +e_A\wedge U'\wedge\operatorname{Pf}_{18}(Q).
$$
这里 $e_A\wedge U=0$。

每份 $D_q$ 模二只剩一条跨边使用 $e_A\otimes f_B$，其余跨边全部使用 Q。因为全部取 G 的项在除去 $s^{q-1}$ 后仍有一个 s 因子。再放入额外的一枚 $h'=e_B+d f_B$，和 $f_B$ 一起在两列作外积就得到 $U'$。于是
$$
        P_1=e_A\wedge U'\wedge\operatorname{Pf}_{18}(K_0)
                 =e_A\wedge U'\wedge\operatorname{Pf}_{18}(Q) .
$$
在这个计数中，指定一处行上的 $e_A$、一处列上的 $f_B$、另一处列上的 $h'$，以及其余位置的匹配后，内部匹配与 $D_q$ 中使用 $e_A\otimes f_B$ 的那条边唯一。没有多乘阶乘。

相加得 $P=e_A\wedge\operatorname{Pf}_{20}(Q)$。R 偶单模且秩二十，所以 $\operatorname{Pf}_{20}(Q)=V_R$ 模二，证法同第一节引用的顶次公式。对偶数 s，式 (1) 也正是这一项，核对完毕。

## 三　整基

在每个位置的 R 上同时施加同一枚负二根反射，双曲面上为恒等，记为 $\rho$。这是整格运算。它固定 $A_{\rm sat}$，对 T 反号。任一有理霍奇类都是有理配对项加 $\lambda T$。若原类 x 整且 $a\ge1$，则 $(1-\rho)x=2\lambda T$ 的整性迫使 $2\lambda\in\mathbb Z$。故
$$
                  \mathrm{Hdg}_{2,\ldots,2}=A_{\rm sat}
                          \oplus\mathbb Z\,\frac{T-P}{2}.
$$

全是列位置时按[纯 S 公式](../MixedSingle/03-volume.md)换用该曲面自己的原始体积及匹配修正。若只是需要为未归一的 T 指定模二代表，则可取低次数曲面纯修正乘 s。下一份在省略唯一一枚行的情形会用这一约定。

这些直接和式的含义是，剩余行列式问题包含一项具体的整除要求。即使某天另行取得有理行列式方向，也不能直接将二分之一删去。
