# L05a：同时保留统一界和端点衰减的多项式证书

**范围。** 仅在 [L05](L05-three-ray-lower-bound.md) 的范围和量词下，$3/2<p<2$。记 $\alpha=(2-p)/p$，令
$$
 d=1-2\alpha+4\alpha^2,\quad
 A_\alpha=\frac{d(1-3\alpha)}{1-\alpha},\quad
 K_\alpha=81+10(1-5\alpha)^2 .
$$
若严格全局最坏点含三个线性无关的标量列外积，L05 的 $\gamma=\|T\|_p^2/\|C_p(T)\|_p^2$ 满足
$$
 \boxed{\qquad 1-\gamma< A_\alpha/K_\alpha
 \ \le\ A_\alpha/81,\qquad A_\alpha/K_\alpha<1/91 .\qquad} \tag{1}
$$
因此任意输入仍是带两列项的上限
$$
 M_p^-\le\max\{M_{p,2}^-,(1-A_\alpha/K_\alpha)^{-1/2}\}.
$$
这里 $81\le K_\alpha<91$，且 $K_\alpha\ge91-100\alpha>91(1-\alpha^2)(1-14\alpha/5)>91A_\alpha$，最后一步见 L05 §5。所以 (1) 比 L05 的已更正估计更紧，并在 $p\downarrow3/2$ 时保留 $A_\alpha$ 的衰减。这不是原题一般下界证明，也不是对已否证的 $A_\alpha/91$ 的恢复。以下为经典推导及有理多项式复现，非 Lean。

## 1. 留下一个四次式

沿用 L05 式 (10) 的分子、分母及 $y>0$。记
$$
 \begin{aligned}
 B_\alpha&=2(1+\alpha)(1-2\alpha)(1-3\alpha)/\alpha-A_\alpha,\\
 c_j&=A_\alpha+B_\alpha\alpha^{2j}+(2\alpha)^{2j}-(1-\alpha)^{2j},\\
 D_n&=(1-\alpha^2)[(2-\alpha/2)^n-(1+\alpha/2)^n-(1-\alpha/2)^n+(\alpha/2)^n].
 \end{aligned}
$$
由 L05 §5 的双曲函数下界，置 $z=(2y)^2$，分母减去 $K_\alpha/A_\alpha$ 倍分子，至少为
$$
 \alpha\sum_{j\ge2}\left(jD_{2j-1}-\frac{K_\alpha c_j}{\alpha A_\alpha}\right)\frac{z^j}{(2j)!}.
$$
注意这是分母的**函数下界**，不要求原分母与下界逐项比较。$j\ge7$ 时 $D_{2j-1}>182$，$c_j<\alpha A_\alpha(2j-4)$，所以这些项均正。对前五项定义
$$
 q_{j-2}(\alpha)=\frac{d}{(2j)!}\left(jD_{2j-1}-\frac{K_\alpha c_j}{\alpha A_\alpha}\right),\quad
 2\le j\le6,\qquad P(z)=\sum_{i=0}^4 q_i(\alpha)z^i .
$$
只需证明 $\alpha z^2 P(z)/d>0$。为此只需检验四个关于 $\alpha$ 的多项式
$$
 q_2,\qquad q_3,\qquad q_4,\qquad \Delta=4q_2P(6)-P'(6)^2 \tag{2}
$$
严格正，其中导数对 $z$ 求。事实上 $P(z)-q_2z^2$ 在 $z\ge0$ 凸，故
$$
 P(z)\ge P(6)+P'(6)(z-6)+q_2(z-6)^2>0.
$$

## 2. 为何有限有理证书覆盖所有参数

先验证次数，不能仅由若干测试点断言多项式正性。恒有
$$
 \frac{d\,c_j}{\alpha A_\alpha}
 =\frac{d(1-\alpha^{2j})-(1-\alpha)\sum_{k=0}^{2j-1}(2\alpha)^k(1-\alpha)^{2j-1-k}}{\alpha}
 +2(1-\alpha^2)(1-2\alpha)\alpha^{2j-2}.
$$
这里用 $2\alpha-(1-\alpha)=-(1-3\alpha)$ 分解幂差。分式的分子在零点消失，故整个表达式是次数至多 $2j+1$ 的多项式。乘上 $K_\alpha$ 后次数至多 $2j+3$；$dD_{2j-1}$ 也不超过这个次数。因此所有 $q_i$ 次数至多 15，$\Delta$ 至多 30。

对 (2) 中各多项式 $f$ 分别取 $N=15,15,15,30$，令
$$
 F(X)=(1+X)^N f\left(\frac{X}{3(1+X)}\right)=\sum_{k=0}^N\binom Nk b_k X^k.
$$
这是次数至多 $N$ 的多项式。用连续整数 $X=1,\dots,N+1$ 上的有理值作精确插值。以下为四组 $b_k$ 各自的最小值，顺序与 (2) 相同：
$$
 \frac{3132181}{1984046400},\quad
 \frac{18877213}{107138505600},\quad
 \frac{19535980931}{3054733071667200},\quad
 \frac{135048960317880072176023757}{1622548617573515926339584000000}.
$$
均严格正，故 $F(X)>0$ 对所有 $X>0$ 成立。代回 $X=3\alpha/(1-3\alpha)$ 即证 (2) 在整段 $0<\alpha<1/3$ 上严格正。由第 1 节及 L05 式 (9)–(10)，(1) 成立。

[配套脚本](check_l05a.py) 使用 Python 标准库的有理数，先取值再按 Newton 前向差分插值，逐点回代核验所有系数；次数上界保证这些系数唯一。仓库根目录运行  `python3 -I MI01/check_l05a.py`。
