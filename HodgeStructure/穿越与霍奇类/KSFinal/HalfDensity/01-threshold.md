# 在任一光滑射影簇上，超过一半的维数怎样迫使全部 Hodge 类代数

令 $X$ 为光滑连通复射影簇。取
$$
 \begin{aligned}
  H_n&=\bigoplus_p H^{2p}(X^n,\mathbb Q)\cap H^{p,p}(X^n),\\
  A_n&=\bigoplus_p\operatorname{im}\big(\mathrm{cl}:CH^p(X^n)_{\mathbb Q}
                     \longrightarrow H^{2p}(X^n,\mathbb Q)\big),\\
  h_n&=\dim_{\mathbb Q} H_n,\qquad a_n=\dim_{\mathbb Q} A_n .
 \end{aligned}
$$
第一行对每个 $p$ 先取交再作直和。$H_0=A_0=\mathbb Q$。这里把各幂的全部余维一起计数，从未预设某个未知次数的投影已经代数。

**定理。** 若有一个正整数 $d$ 使 $A_d\ne H_d$，则
$$
                  \frac{a_n}{h_n}\le\frac12+O_{X,d}(n^{-1/2}).
$$
因此下列两件事等价。

1. $X$ 全部幂上的普通有理霍奇猜想成立。
2. $\displaystyle\limsup_{n\to\infty}a_n/h_n>1/2$。

另一方向显然。这里给出正向的有限构造，明确哪些代数操作会恢复每个预先指定的低次幂。不需要标准猜想、Hodge 投影代数性或数值等价与同调等价相同。

## 1　有限输入的实际构造

固定 $n\ge d\ge1$，写 $n=rd+t$，$0\le t<d$。在 $n$ 个位置中指定 $r$ 个互不相交、各有 $d$ 个位置的块。对第 $j$ 块，记 $\pi_j$ 为投到该块的投影，$p_j$ 为投到其余位置的投影，保留各块内部的次序。对 $a,b\in A_n$ 取
$$
                C(a,b)=
              \sum_{j=1}^r(\pi_j)_*
                   \bigl(p_j^*((p_j)_* a)\smile b\bigr)\in A_d .
 \tag{1}
$$
这只是已知代数循环的推前、拉回及乘积。用 $U,V\subseteq A_n$ 表示任意两份已知代数子空间，不要求知道整个 $A_n$。定义
$$
       K_{n,d}=\sum_{j=0}^r(-1)^j
               \binom rj\,\frac{1}{j+1}\binom{2j}j\,h_{n-dj}.
 \tag{2}
$$
若
$$
                         \dim U+\dim V>h_n+K_{n,d},
 \tag{3}
$$
则 $1$ 和全部 $C(a,b)$，$a\in U,b\in V$，已经有理张满 $H_d$。实际只需在两边基向量上计算。尤其可取 $U=V$。

## 2　未被覆盖的方向会同时排除多少高次类

采用 Poincaré 配对 $\langle x,y\rangle=\int x\smile y$。它在每个 $H_n$ 上非退化。确实极化使有理纯 Hodge 结构完全可约，对偶性给每一阶的 Tate 部分配上全部互补阶的 Tate 部分。这里仅需非退化性，无需要求对偶基已由代数类给出。

若第一节所称的张成失败，取 $0\ne\xi\in H_d$ 垂直于 $1$ 和所有给定输入的 (1)。特别地 $\int\xi=0$。令 $W=H^*(X,\mathbb Q)$，则 $H_n$ 是联合 Hodge 圆在 $W^{\otimes n}$ 上的有理不变子空间。暂时只用 Hodge 作用，允许线性算子在不同次数之间移动。定义
$$
       N:W^{\otimes d}\to W^{\otimes d},\qquad N(y)=(\int y)\xi .
$$
它秩一且平方为零，保持圆周作用。令 $T=\sum_{j=1}^r N_j$ 分别在 $r$ 个不交块上作用，尾部保留恒等。分次符号无歧义，因为积分只用顶次，$\xi$ 也只有偶次。按投影公式，
$$
                  \langle Ta,b\rangle=\langle\xi,C(a,b)\rangle =0
                           \qquad(a\in U,\ b\in V).
$$
所以 $TU\subseteq V^\perp$。由秩与核维数公式，
$$
                \dim U+\dim V\le h_n+\dim\ker(T|_{H_n}).
 \tag{4}
$$
注意 $T$ 本身既不要求也不宣称是代数对应。它只在反证中出现；真正生成低次类的是 (1)。

[下一份](./02-kernel.md)证明 $\dim\ker(T|_{H_n})=K_{n,d}$，从而 (3) 给出矛盾。[第三份](./03-density.md)证明固定 $d$ 后 $K_{n,d}/h_n=O_{X,d}(n^{-1/2})$。若 $X$ 为点，则显然全部成立，以下只论正维。
