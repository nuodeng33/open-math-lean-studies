# 447　从典范零点的两张提升里选一份，恰好只留一枚截面

沿 [442](./442-prym-residue.md)，$p:C\to Y$ 为带分歧 $B$ 的光滑双盖，$p_*\mathcal O_C=\mathcal O_Y\oplus L^{-1}$，$\deg L=e\ge1$，$Y$ 属 $g\ge1$。取一枚非零全纯微分 $\omega$，其零除子 $\Gamma$ 为 $2g-2$ 枚互异点并避开 $B$。本页不要求 $Y$ 到椭圆有映射。

**手证。** 在 $\Gamma$ 各位置的两枚提升中分别取一枚，可以使得到的有效除子 $M$ 满足
$$
                                 h^0(C,\mathcal O_C(M))=1 .            \tag{1}
$$

## 一　用同一组点同时分开两批截面

若 $\Gamma$ 为空，结论显然。以下写
$$
                  U=H^0(Y,K_Y),\qquad V=H^0(Y,K_Y L^{-1}),
                            \qquad b=\dim V .
$$
两者在 $\Gamma$ 上取值，在每点任定标架。可以取 $b$ 枚位置 $J\subset\Gamma$，使这批位置的评价在 $U^\vee$、$V^\vee$ 中都线性独立。

确实，对任意分拆 $\Gamma=S\sqcup T$，$U$ 在 $S$ 上的评价秩为
$$
           |S|+1-h^0(Y,\mathcal O_Y(S))\ \ge\ \lceil |S|/2\rceil ,
$$
用 Riemann–Roch 与 Clifford 即得，因 $S$ 包含于典范除子。另一方面 $V$ 在 $T$ 上的评价核为
$$
              H^0(Y,\mathcal O_Y(S)L^{-1}),
$$
维数至多 $\lceil |S|/2\rceil$。若无截面则直接，若特殊则 Clifford 用次数 $|S|-e\le |S|-1$，否则 Riemann–Roch 给更小或相同的界。故 $U$ 在 $S$ 与 $V$ 在 $T$ 上的两秩之和至少 $b$。由线性拟阵交即得 $J$，可直接用 [367 第一节](./367-arbitrary-plane.md) 的最短增广路证明，把最后的四十五换成这个 $b$。

## 二　有限个正负号就够

在 $C$ 上允许在全部 $p^{-1}\Gamma$ 有至多一阶极点。每份这样的函数唯一写成
$$
                           \frac{a+w c}{p^*\omega}
$$
这里分子分母均按拉回的 $K_Y$ 计算，$a\in U,c\in V$，$w$ 是 $p^*L$ 上的开根截面，省略对 $a,c$ 的拉回。此处 $p^*\omega$ 作为线丛拉回截面，仅在 $p^{-1}\Gamma$ 消失。

要使该函数只有在 $M$ 才允许有极点，规定其在另一半的分子为零。于是以各位置固定的一枚非零值 $w_j$ 及可自由指定的符号 $\epsilon_j$，需要
$$
                           a(q_j)+\epsilon_j w_j c(q_j)=0
                                 \qquad(q_j\in\Gamma).                \tag{2}
$$
乘任一 $u\in U$ 的对应评价，并按 $\omega$ 的各单零取留数权。$au/\omega$ 为亚纯微分，其总留数零。因此
$$
                       \sum_{q_j\in\Gamma}\epsilon_j\,v_j
                                       u(q_j)c(q_j)=0
                                   \qquad(u\in U),                     \tag{3}
$$
其中每个 $v_j$ 为固定非零常数。

选 $b$ 个 $u$，使它们在 $J$ 上的评价为可逆方阵。以 $V$ 的基写 (3)，行列式由 Cauchy–Binet 展开为 $\prod_{j\in J'}\epsilon_j$ 的线性组合，$J'$ 遍历 $b$ 元子集；$J$ 那一项的系数非零。因为不同子集在全体符号上给独立字符，有一份实际选择令行列式非零。$b=0$ 也可直接略去这一步。

于是可以使 (3) 强制 $c=0$。再由 (2)，$a$ 必为 $\omega$ 的标量倍数，所给函数恒定，证得 (1)。
