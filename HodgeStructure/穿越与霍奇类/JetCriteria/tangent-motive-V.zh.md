# 二次切面整分拆五　顶部输入只在交复形项留下一个带符号的余项

设[第一份](./tangent-motive-I.zh.md)的假设成立。记公共零点 $Z$，在 $D$ 内以 $\iota$ 表 $Z\times Q_y$ 的包含。沿用 $j:F=Z\times Q_v\to\widetilde\Delta,\ p:F\to Z$。在 $F$ 上写 $h=H|_{Q_v}$，省略从 $Z$ 的拉回记号。定义
$$
   \omega_v=\eta_v+(-1)^r
               \sum_{a=0}^{r-1}\ell^{r-a}h^a,
        \qquad \chi(z)=j_*(\omega_v p^*z).                           \tag{1}
$$
注意这里的号来自按 $\int\eta\lambda_+=(-1)^r$ 给正族命名；$T$ 所使用的旗标仍按 $\int\eta\lambda=1$ 选用。

**顶部位置。** 在[第三份](./tangent-motive-III.zh.md)给出的整分拆下，
$$
          \iota_*(z\times[Q_y])=(0,\ldots,0,\chi(z)),
                       \qquad \chi(z)\in P_\Delta .                   \tag{2}
$$
其中 $z\in\mathrm{CH}_{k-2r}(Z)$，则 $\chi(z)$ 在 $\widetilde\Delta$ 上为 $k-r$ 维。该公式仍可乘任意额外光滑射影簇。故 [KS492](../K3Network/492-contact-kernel.md) 的 $J_k$ 在此几何条件下恰为 $\ker\chi$。

## 一　直接核对例外上的次数

计算
$$
   j^*\chi(z)=(\ell-h)\omega_v p^*z
          =\left[\ell\eta_v+(-1)^r(\ell^{r+1}-\ell h^r)\right]p^*z . \tag{3}
$$
将 (3) 乘 $a_i$ 并沿 $p$ 推前，$0\le i<2r$。常数项不够取顶次，另两项只有 $i=r$ 能有贡献，且恰相消。故 $R\chi=0$。

以 $j_*(\eta_v p^*z)$ 起步，按 (1) 所作的修正全在 $U_i$ 的像内且 $i<r$，所以 (1) 正是将起步类投进 $P_\Delta$。由 (3) 分别用 $o_v$ 和 $\lambda_-$ 作测试得
$$
            \ker\chi\subseteq\ker(\ell^{r+1})\cap\ker(2\ell).         \tag{4}
$$
后一个系数二不能在这一计算中直接丢掉，因为 $h^r$ 与 $\eta_v$ 模二相同。相反，用 $\lambda_+$ 测试恒得零。另有
$$
                           \chi^t\chi=2(-1)^r\ell
$$
作为算子，右侧为乘法。确实用 $\omega_v$ 乘 (3) 后积分，只有 $\ell\eta_v^2$ 一项达到顶次且非零。

## 二　按实际分拆送回 $D$

用第二份的旗标，$\pi_{y*}T(\eta_v)=1$。故按第三份 (3)，将 $j_*(\eta_v p^*z)$ 从判别式项送到 $\widetilde D$ 再推到 $D$，恰得 $\iota_*(z\times[Q_y])$。而对 $a<r$，$\pi_{y*}T(h^a)=0$ 是单纯的维数结论。因此即使先作 (1) 的全部修正再推，也不改变该值。这就证得 (2)，尤其普通 $X$ 的每一项均为零。

## 三　直接与判别式关系群相交

给一枚 $F$ 上的类 $w\in\mathrm{CH}_{k-r}(F)$，满足 $p_*w=j_*w=0$。按 $a_i,\eta_v,o_v$ 基展开，$o_v$ 系数已经是零。设 $\eta_v$ 的系数为 $z$。则按 (1)，该展开可唯一改写成
$$
                 w=\omega_v p^*z+
                          \sum_{i=0}^{2r-1}a_i p^*z_i.
$$
由 $Rj_*w=0$ 与 $R\chi(z)=0$，再用 $RU$ 可逆，得每一 $z_i=0$，从而 $\chi(z)=0$。反之每枚 $z\in\ker\chi$ 都给这样一份 $w$，并有
$$
                          p_*(\lambda_+ w)=(-1)^r z .
$$
故这里不但知道 $J_k$，还把 $K_{k-r}$ 的每个关系本身用同一式子唯一写出。此结论允许 $\ell\ne0$。
