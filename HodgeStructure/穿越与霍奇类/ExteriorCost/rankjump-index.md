# 仅查看任意小固定比例的有序字母，计量损失至多为对数上的常数倍

沿 [423](./rankjump-orbits.md)，本页证明该页式 (1)。记 $Q=Q_G(T)$。全部常数只依 $\rho$。用
$$
                               \epsilon=\rho/1000 .
$$

## 一　控制不能独动的余量

先证 $r\log M\ll_\rho\log(2Q)$。

若 $0<r\le M^{7/8}$，在有序 $T$ 元表中记录这批 $r$ 枚字母出现的位置，得 $Q\ge\binom Tr$，从而 $\log Q\ge r\log(T/r)\ge r\log M/10$，最后一步对足够大 $M$ 成立。

以下 $r>M^{7/8}$。若 $r_0\ge\epsilon r$，取若干完整小块组成 $A$，使
$$
                          \epsilon r/2\le a=|A|\le T .
$$
可逐块加入，每次至多增加 $M^{1/4}$。在其集合稳定子中，$A$ 内单点块逐点固定，其余块至多 $a/2$ 个。块内置换合计阶至多 $M^{a/4}$，故由 423 式 (4)
$$
                 \log Q\ge\log(a!)-\tfrac12 a\log a-\tfrac14 a\log M
                              \gg_\rho r\log M .
$$
这里 $\log a\ge(7/8)\log M+\log(\epsilon/2)$。

若 $r_0<\epsilon r$，由 $r>M^{7/8}$ 及 423 式 (5)，得
$$
        \log[G:K]\le2\epsilon r\log M,\qquad r_3\le10\epsilon r .
$$
故第一批或第二批中至少有 $r/3$ 枚字母。令 $a$ 为不超过 $\rho r/12$ 的最大偶数。

* 若第一批足够，任选其中 $a$ 枚作 $A$。由 423 式 (2)，$K$ 在这些位置的所有可能置换总数至多 $\exp(o(r\log M))$，因第一批大块均用该界。故 $\log Q\ge\log(a!)-2\epsilon r\log M-o(r\log M)$。
* 若第二批足够，在每个对角组内尽量两两配块，所配字母占该组至少三分之二。按同步编号，把每对块中的对应字母配成对。在全体至少 $r/9$ 对中，任选 $a/2$ 对组成 $A$。$K$ 固定每个块，配对两端完全同步，故 $|\bar K_A|\le(a/2)!$。于是 $\log Q\ge \log(a!)-\log((a/2)!)-2\epsilon r\log M$。

两者均 $\gg_\rho r\log M$，例如 $a\ge\rho r/13$ 且 $\log(a/2)\ge(4/5)\log M$，足够扣除所列误差。这样 423 式 (3) 对任意 $r$ 得证。

## 二　独动交错块间的排列数

若 $r\ge M/2$，第一节已能控制 $\log(M!)$。否则令剩下的独动大块长度为 $b_1,\ldots,b_l$，其和 $s=M-r>M/2$。因 $G$ 中含整份交错直积，
$$
 \begin{aligned}
 \log[\mathfrak S_\Omega:G]
    &\le r\log M+l\log2+\log\frac{s!}{\prod b_i!}\\
    &\le r\log M+l\log2+\mathcal E,\qquad
           \mathcal E=\sum_i b_i\log(s/b_i).
 \end{aligned}
$$
末步可按概率 $b_i/s$ 取多项式展开。若 $l=1$，已够。若 $l\ge2$，因至多一个 $b_i>s/2$，有 $\mathcal E\ge(l-1)M^{1/4}\log 2$。

在各块中取 $a_i=\lfloor\rho b_i\rfloor$ 枚组成 $A$，$a=\sum a_i\le T$。集合稳定子在 $A$ 上至多同时置换 $l$ 个分组并在每组内任意置换。故
$$
                        Q\ge \frac{a!}{l!\prod a_i!}.
$$
用 $\log(v!)=v\log v-v+O(\log(2v))$ 且 $a=\rho s+O(l)$、$a_i=\rho b_i+O(1)$，得到
$$
                         \log Q\ge\rho\mathcal E-O(l\log M).
$$
因为在 $[1,M]$ 上 $v\log v$ 的导数为 $O(\log M)$，全部取整误差已被计入。由 $\mathcal E$ 的下界可吸收这些误差。结合第一节即证。
