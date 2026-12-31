# 先定所有秩，再解余维三角表，最后才扭转

承接[第一份的式 (3) 到 (6)](./pure-powers-I.zh.md)。本页解决两个相互关联的问题。若末端反解得大分母，如何不改早已确定的秩？若较低余维的误差随扭转增长，如何在更高余维消去它，且保持所有扭转为正并充分大？

## 1 只用固定丛

在形式变量 $L,z_1,\ldots,z_r$ 中给 $L$ 权一，给 $z_i$ 权 $p_i$。对每个 $1\le p\le n$，令 $\mathcal A_p$ 为权 $p$ 且至少含一个 $z_i$ 的全部单项式表。把单项式按实际 Chow 乘积求值即可。直接用形式单项式，不依赖它们在 $X$ 上是否独立。

对每个 $A\in\mathcal A_p$，预选秩零整虚丛 $\gamma_A$ 和正整数 $m_A$，使其在有理 Chow 上
$$
    {\rm ch}_p(\gamma_A)=
            \frac{(-1)^{p-1}}{(p-1)!}m_A A,\quad
    {\rm ch}_j(\gamma_A)=0\quad(j\ne p).
$$
用主稿第 1126 份的有理陈特征满性，最后清一次分母即可。于是对 $\beta=\pm\gamma_A$，
$$
 c_{<p,\ >0}(\beta)=0,\qquad c_p(\beta)=\pm m_A A,\qquad
                 c(\beta)=\exp(\pm m_A A)
$$
取至余维 $n$。每一符号可独立选一个固定 $a_b$ 和足够大的秩 $R_b$，使 $R_b[\mathcal O_X(-a_bL)]+\beta$ 由实际丛 $F_b$ 表示。取 $R_b$ 为 $d_0$ 的倍数且至少 $n$，可再增加。用足够多的负扭转满射到虚丛负端，取核加正端。允许的空位也可用 $\beta=0$ 填补。

## 2 预留有限个增长速度

把 $q$ 暂视为参数。每份可调标量只允许
$$
                      \lambda_b^{-1}=c_b q^{\mu_b},
               \qquad c_b\in\mathbb Q_{>0},\quad
                    \mu_b\in\mathbb Q\cap[0,1).
$$
由下列递推**预先**列明会用到的指数。初始 $\mathcal S_0=\varnothing$。对 $p=1,\ldots,n$ 置
$$
 \begin{split}
 \mathcal E_p&=\{0\}\ \cup\
  \left\{ l_0+\sum_{\mu\in\mathcal S_{p-1}} l_\mu\mu:
    l_0+\sum l_\mu=p,\quad \sum l_\mu\ge1,\quad l_0,l_\mu\in\mathbb N\right\},\\
 \mathcal S_p&=\mathcal S_{p-1}\cup\{e/p:e\in\mathcal E_p\}.
 \end{split}
$$
各表有限且 $\mathcal E_p\subset[0,p)$，$\mathcal S_p\subset[0,1)$。

在每个组 $j$ 内，对每个 $p,A\in\mathcal A_p,e\in\mathcal E_p$，预留 $2^{p-1}$ 份 $\beta_b=\gamma_A$ 和同样多份 $\beta_b=-\gamma_A$ 的固定丛，全部使用 $\mu_b=e/p$。各组可再加空位使 $h_j\ge n+1$。至此所有秩、所有辅助空间和所有丛已经固定，完全不取决于尚未选择的 $c_b$。现在按[第二页](./pure-powers-II.zh.md)选择全部有理线性式和 $x_i$。

## 3 为什么余维 $p$ 时只需要这些指数

假设所有首个可能非零陈次数小于 $p$ 的丛都选定了 $c_b$。对其它丛先按 $\beta_b=0$ 计算。考察第一页 (4) 的 $p_i=p$ 的行。由 (5)，完全不含正陈次的项已为零。其余每一单项均含至少一个 $z_i$，故在 Chow 侧属于 $\mathcal A_p$ 的有理张成。

检验这批项的 $q$ 次数。每一份 $L$ 来自 $qL$ 或 $a_b\lambda_b^{-1}L$，前者伴一份 $q$，后者伴一份 $\lambda_b^{-1}$。每个 $c_t(\beta_b)$ 增加余维 $t$，同时伴 $t$ 份 $\lambda_b^{-1}$。其余线性式只含 $w$。故总共有 $p$ 个标量位置，至少一份是来自已有丛的 $\lambda_b^{-1}$。其 $q$ 指数恰在 $\mathcal E_p$ 中。目标 $z_i$ 本身使用指数零。由此需要消去的差在每行都是
$$
            \sum_{A\in\mathcal A_p,\ e\in\mathcal E_p}
                              y_{i,A,e}\,q^e A
$$
的形式，系数有理。把没有 $p_i=p$ 的行补零。逐对 $(A,e)$ 用第一页的可逆矩阵 $M^{(p)}$ 求出每组需要贡献的有理系数。此时仅精确满足 $p_i=p$ 的行，补的零行不构成对其它 $p_i$ 的额外假定。

由第一页的公式，每组在该次数的可调系数就是
$$
                    m_A\left(\sum_+c_b^p-\sum_-c_b^p\right).
$$
它能取任意有理数。事实上
$$
 \sum_{\nu=0}^{p-1}(-1)^{p-1-\nu}\binom{p-1}\nu
           \big((M+t+\nu)^p-(M+\nu)^p\big)=p!\,t .
$$
这是 $p-1$ 次有限差分。先按目标选有理 $t$，再选大正整数 $M$ 使所有底数都严格正。正负项各恰有 $2^{p-1}$ 份，按重数填入预留位置。包括目标数为零的情形。因本次的新丛在较低余维完全无贡献，逐层归纳得到全部 (4)。这一过程对任意正 $q$ 先作形式恒等式，不需要数值拟合。

## 4 所有丛最终都是整丛且充分正

取正整数 $D$ 清掉全部 $\mu_b$ 的分母。令 $q=Q^D$。则 $q\lambda_b=c_b^{-1}Q^{D(1-\mu_b)}$ 的指数为**正**整数。选 $Q$ 为充分大且充分可除的正整数，使所有 $q\lambda_b$ 及 $q b_0$ 同时为整，亦可任意大。固定这一个 $q$ 后，所有 $\lambda_b$ 均为正有理数。再将 $k$ 取为充分大的 $d_0$ 次幂，使全部 $k\lambda_b k_{i(b),j}$ 及 $kb_j$ 均为整且充分大。于是(2) 所需几何条件同时成立。空位取 $\lambda_b=1$。

因此，分母变大只要求扭转增大，不会改动预留秩。较低层扭转引起的高层偏差也已在有限指数表中逐次扣除。这两项是把单独纯幂合并到一张全对称覆盖时需要额外验证的地方。
