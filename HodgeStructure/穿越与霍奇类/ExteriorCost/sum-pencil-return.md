# 自伴随与任意矩阵的两种情形都能完整反向插入

沿 [269](./sum-pencil-press.md)。$\mathcal J=\{P:\tau P b\in\mathfrak g\}$ 满足

* 若两张 $V_i$ 均自对偶，记各自非退化不变型为 $B_i$，则 $\mathcal J$ 含 $B_1\otimes B_2$ 的全部自伴随算子。
* 若有一张不自对偶，$\mathcal J=\operatorname{End}V$。

## 一　总次数为偶数的幂张量

从 269(2)–(3) 先证
$$
              X^a\otimes Y^b\in\mathcal J
          \qquad(a+b\text{ 偶},\ X\in\mathfrak g_1,\ Y\in\mathfrak g_2).
\tag{1}
$$
这里 $a,b\ge0$ 仅表示次数。次数零已知。逐次增加总次数，同次先做 $a,b\ge1$，此时用 $X^{a-1}\otimes Y^{b-1}$ 与 $X\otimes Y$ 的对称乘积，除二即得。

为做纯幂，使用第二张 $\mathfrak g_2$ 的迹型 $\operatorname{tr}_{V_2}(UV)$。此型非退化，因每个简单因子作用非零，限制至该因子不为零（可用根对应的 $\mathfrak{sl}_2$ 中权元的平方迹），不同因子正交。故取此型的正交归一基 $Y_l$，有
$$
        \sum_l Y_l^2=\frac{\dim\mathfrak g_2}{\dim V_2}\,\operatorname{id}.
$$

左侧与全李代数交换，按不可约性为标量，再取迹即可。对正偶 $a$，已得到同次的 $X^{a-1}\otimes Y_l$。与 $X\otimes Y_l$ 用 269(3) 后求和即给 $X^a\otimes I$，因为 $\dim\mathfrak g_2>0$。互换两张完成全部端点。这里正是要求两张都非平凡的地方。

## 二　反序号与偶次像

令 $\mathfrak h=\mathfrak g_1\oplus\mathfrak g_2$。在包络代数 $U(\mathfrak h)$ 上用反自同构 $\iota$，对 $\mathfrak h$ 作负号。按 PBW 对称化与极化，$\iota$ 的正一部由 $X^aY^b$、$a+b$ 偶线性张成。也可以直接把任一词改成全对称次序的平均加低次词，再取正一投影；换序之差为李括号会降低次数，对称项在 $\iota$ 下的符号恰为总次数奇偶。两张给的元交换，所以可分别极化。故由 (1)，这整个正一部在 $V$ 上的像都在 $\mathcal J$。

外张量 $V$ 对 $\mathfrak h$ 不可约，因两群连通，故包络代数在 $V$ 上给全矩阵代数。若各 $V_i$ 自对偶，$\iota$ 在像上诱导 $B_1\otimes B_2$ 的伴随。给任一自伴随矩阵，取任意包络代数原像再与 $\iota$ 平均即得。

若有一张不自对偶，则 $V,V^\vee$ 为不同构的不可约模。其零化理想是不同的极大双边理想，因为像是全矩阵代数，而后者只有一个不可约模同构类。按互素理想分解，包络代数能在 $V$ 取任一指定矩阵、同时在 $V^\vee$ 取零。此元素加上 $\iota$ 像仍读出同一指定矩阵，故所有算子皆达到。
