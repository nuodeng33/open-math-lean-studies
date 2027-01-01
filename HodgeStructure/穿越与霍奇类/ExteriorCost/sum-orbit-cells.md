# 交错群中的任意两份小指数子群，所有相对位置一起只付两端各自的线性对数费用

设 $T=A_m$，$m\ge5$。对每一个 $R\le T$ 都可分别指定正整数 $D_R$，使
$$
                \log D_R\ll\log[T:R],\qquad
         [T:R\cap\alpha(R')]\ \mid\ D_R D_{R'}
                 \quad(\alpha\in\operatorname{Aut} T).               \tag{1}
$$
注意两个输入可以不同，给定一边时还不知道另一边。对同一 $T$ 的不同拷贝可按一套同构取值。若 $T$ 非交错单群，[155](./sum-orbit-simple.md) 已有 (1)，因可由指数较大者承担平方截断内全部候选。故 (1) 将 [159 第三节](./sum-orbit-paired.md) 的末项一律改成 $O(\log(2b))$，该结论仍保留了 $\log[\Gamma:D]$。特别取 $R'=R$，所有交错群上的传递集的 $\Delta$ 都至多为其大小的某个固定次幂。

## 一　只看子群内所有三循环

原群阶有界的有限多例可直接取 $D_R=|T|$（$R=T$ 则取一）。以下 $m$ 充分大，自同构均由 $S_m$ 共轭给出。只须将 $R$ 由下列更小的群代替：把 $R$ 内所有三循环的支撑看作三元边，按连通分量分块，取各块的交错群直积 $J_R$。任意两支撑相交的三循环群生成其并集上的交错群，沿相交链即可得到 $J_R\subset R$。同时 $R$ 保持该分块。

设非单点块有 $u$ 个、单点有 $s$ 个，全部块长按降序为 $\mathbf a=(a_1,\ldots,a_t)$。逐点固定非单点各块的群在 $s$ 点上没有三循环，故由[无三循环的 Bochert 界](https://lemmata.iol.berlin/small-index-subgroups/) 得
$$
       |R|\le u!\left(\prod_i a_i!\right)\frac{s!}{\lceil s/2\rceil!},
       \qquad M_{\mathbf a}:=\frac{m!}{\prod_i a_i!}\ge s!\,(u!)^3 .
$$
后一式先逐块加入所有非单点块，第 $j$ 次加入因前面已至少 $3(j-1)$ 枚，给出的二项系数至少 $\binom{3j}3\ge j^3$。再加入单点即可。又
$\log(s!/\lceil s/2\rceil!)\le(2/3)\log(s!)+O(1)$，故
$$
           \log M_{\mathbf a}\ll\log[T:R]\quad(R\ne T).
$$
沿 [148 第三节](./sum-orbit-young.md)，$r=m-a_1\le\log_2 M_{\mathbf a}$，且
$$
                  \sum_{i>1}a_i\log(m/a_i)\ll\log M_{\mathbf a}.
$$
确实用 148 的 $r$ 代替对数里的 $m$ 后只差 $r\log(m/r)\le\log\binom mr$。$R=T$ 时取一块，恰有 $r=0$。以下各项在 $r=0$ 时均由另一端承担。

## 二　按端点支付共同分母

对另一端分块 $\mathbf b$ 写 $s'=m-b_1$，交块表为 $c_{ij}$。所求指数整除
$$
                   2^{t_{\mathbf a}+t_{\mathbf b}-1}
                              \frac{m!}{\prod_{ij} c_{ij}!}
$$
（两端均为一块时直接完毕）。因为同时保存各行各列的置换中，只需检查每行每列的奇偶，而总奇偶同时由任一侧给出。该二幂可由两端非零的 $r,s'$ 分别按 $2^{2r},2^{2s'}$ 支付。

写 $v=m-c_{11}\le r+s'$，把阶乘比拆成 $\binom mv$ 和剩余格子的多项系数。若 $r\ge s'$，由 $\mathbf a$ 端支付所有 $v\le u'=\min(2r,m)$ 的二项系数，一份固定公倍数为
$$
                    \binom m{u'}\operatorname{lcm}(1,\ldots,u').
$$
沿 148 第一节及 $\binom m{u'}\le\binom mr^2$，对数为 $O(\log M_{\mathbf a})$。对 $r<s'$ 则换另一端支付。

考虑剩下 $v!/\prod_{(i,j)\ne(1,1)}c_{ij}!$，按素数幂 $q=\ell^j\le v$ 使用 Legendre 公式。对 $\mathbf a$ 端取
$$
                h_q=\#\{i>1:a_i\ge\sqrt{m q}\},
       \qquad  M_q=\sum_{i>1,\ a_i<\sqrt{m q}}a_i
$$
并在另一端取 $h'_q,M'_q$。第一行、第一列恒作大块。

分子下取整改用原数，分母只减去大块互交处的项，故本层贡献至多
$$
          (1+h_q)(1+h'_q)+(M_q+M'_q)/q .
$$
由两端分别按
$$
         {\bf1}_{q\le2r}\big(4+2h_q^2+\lfloor M_q/q\rfloor\big)
$$
和对端的同式支付 $\ell$ 指数即可。因为必有一端指示函数为一，而若 $q>2r$，则 $h_q=0$ 且 $M_q/q<1/2$。

按 $\Psi$ 估计与二进分组同 148。常数部分共 $O(r)$，平方项
$\sum_q h_q^2\log\ell\ll\sum_{i,j>1}a_i a_j/m\le r$。每个 $a_i$ 的质量项只在 $a_i^2/m<q\le m$ 用到，费用至多 $O(a_i(1+\log(m/a_i)))$。故各端均在第一节给出的预算内，所取整数都在未知对方前已经指定。(1) 成立。
