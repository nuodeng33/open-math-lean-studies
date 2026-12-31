# 不超过三倍余维加二个自由参数即可做一般截面检验

沿用[第 3 份](./03-generic.zh.md)。固定 $n=2p\ge4$。将 $L$ 换成固定很丰沛幂，以 $D$ 计新次数。下面对每个充分大 $D$ 给出一个无基点线性子系
$$
 W_D\subset H^0(X,L^D),\qquad \dim W_D\le 3p+3 .
$$
它同时满足第 3 份所需的全部乘法满射，故第 4 份的代数性判据只用一般性相对于 $\mathbb P(W_D)$。参数数目上界 $3p+2$ 与 $D$ 无关。未声称最小。

## 1　固定有限投影

取 $N=n+1=2p+1$ 个无公共零点的截面 $x_1,\ldots,x_N\in H^0(X,L)$。所得至 $\mathbb P^{N-1}$ 的映射有限，因为 $L$ 丰沛。取 $\ell=\sum x_i$，并取
$$
 W_D=\left\langle x_i^D\ (1\le i\le N),\
 \ell^{D-N}x_i^N\ (1\le i\le p+2)\right\rangle .
 \tag{1}
$$
无基点，Bertini 给一般光滑截面。记 $R=\mathbb C[x_1,\ldots,x_N]$。对 $s\ge N$，有
$$
 R_{s-N}\otimes H^0(X,K_X\otimes L^N)
    \twoheadrightarrow H^0(X,K_X\otimes L^s).
 \tag{2}
$$
确实 $K_X\otimes L^N$ 按有限投影推前后是零正则的。检验正则性的正扭消失对 $1\le i\le n$ 都由 $N-i>0$ 及 Kodaira 消失给出。

## 2　一个单项式完全交

在 $A=R/(x_1^D,\ldots,x_N^D)$ 中，乘 $\ell^{D-N}$ 给同构
$$
 A_{pD}\xrightarrow{\sim} A_{(p+1)D-N}
$$
这里取 $D\ge N$。这是 $(\mathbb P^{D-1})^N$ 上的硬 Lefschetz 定理，源与目标的次数和为 $N(D-1)$，每个 $x_i$ 对应第 $i$ 因子的超平面类。

次数 $pD$ 的非零单项式必被某个 $x_i^N$，$i\le p+2$，整除。否则总次数至多
$$
 (p+2)(N-1)+(p-1)(D-1)<pD
$$
末式只需 $D>(p+2)(N-1)-(p-1)$。于是 (1) 在多项式环中生成次数 $(p+1)D-N$ 的所有单项式的线性组合，准确说
$$
 W_D\,R_{pD-N}= R_{(p+1)D-N}.
$$
乘以更高次数即得同一结论对所有 $k\ge p$ 成立，式中两侧的 $p$ 改为 $k$，而 $W_D$ 不变。

## 3　回到任意原簇

由 (2)，
$$
 W_D\otimes H^0(X,K_X\otimes L^{kD})
          \twoheadrightarrow H^0(X,K_X\otimes L^{(k+1)D})\qquad(k\ge p).
$$
目标限制到 $B$ 满射。用伴随公式正得第 3 份式 (1) 的全部版本。因而同一个一般截面可用于任意有限厚度 $m$，并同时处理固定 $X$ 的所有有理霍奇输入。第 3 份的域导子和第 4 份的泛关联都只需要这套较小的线性系。后面在全部微分次数上使用的上同调消失另外假定完整线性系，不能由这里的标量乘法直接替代。
