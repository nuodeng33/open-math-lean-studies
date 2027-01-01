# 341　任意辅助积的广义霍奇猜想也可同次原样传递

延续 [331](./331-arbitrary-auxiliary.zh.md) 的后选辅助积 $Z$，用 [337](./337-linked-all-powers.zh.md) 的所有次数 $d\ge5$ 的相关镜像及五次原簇任意混合积 $D'$。则
$$
        \mathrm{GHC}(D'\times Z)\quad\Longleftrightarrow\quad
        \mathrm{GHC}(Z)
$$
指同一张簇全体次数、全体余维的有理广义霍奇猜想。这里不要求辅助积的全部幂。还可以把辅助簇的选择拓展到任意其上同调全由 $\mathfrak a$ 平凡作用的额外位置。特别若 $D'$ 仅由镜像组成，任意层数严格小于所有奇维镜像维数、且严格小于所有偶维镜像维数减一的辅助上同调都允许。这由 [329](./329-every-lower-level.zh.md)、[333](./333-even-powers.zh.md) 的伴随权比较给出。

## 一　仍然只需要一张辅助积

用 331 的来源满射分解，任一上同调次数的目标均由有限份
$$
                          W\otimes R
$$
经实际代数对应满推，允许 Tate 平移。$W$ 是 340 的具体变动张量位置，实际重 $a$；$R\subset H^b(Z,\mathbb Q)$ 是被 $\mathfrak a$ 消去的有理子霍奇结构。总权若由 $a+b$ 改成 $j$，对应的余维变化为 $(j-a-b)/2$。可极化纯结构半单，故任何层数至多 $j-2c$ 的有理子结构都能先在这些来源的直和中提升成同层数的有理子结构，再投到各项。以下只须看一项，记所投子结构为 $P$。

## 二　用整份同层分量取系数

把 $W_{\mathbb C}$ 对 $\mathfrak a$ 按不可约表示的圆层数 $\ell$ 分组，记同组之和为 $(W_\ell)_{\mathbb C}$。这些组都在有理数上定义。镜像辛或奇正交理想各自在有理上定义，Dynkin 图不产生权的非平凡置换；二维小因子的理想可互换，但标准表示的圆权全为 $\pm1$，所以互换不改变层数。按 340 的最高权公式和 Galois 下降即得。各组均为子霍奇结构，投影也保持霍奇分解。

记 $P_\ell$ 是 $P$ 到 $W_\ell\otimes R$ 的投影。令
$$
                 R_\ell=\operatorname{im}
                       ( W_\ell^\vee\otimes P_\ell\to R)
$$
为自然收缩所得的有理子霍奇结构。则
$$
                 P_\ell\subset W_\ell\otimes R_\ell,\qquad
                 \ell(R_\ell)\le j-2c-\ell.                         \tag{1}
$$
这里 $\ell(R_\ell)$ 指层数，零空间略去。证明后一式时须利用 $\mathfrak a$ 而不能仅用收缩的形式次数。复化后按不可约型写
$$
       (W_\ell)_{\mathbb C}=\bigoplus_{\lambda}V_\lambda\otimes C_\lambda,
       \qquad (P_\ell)_{\mathbb C}=\bigoplus_{\lambda}V_\lambda\otimes B_\lambda,
                   \quad B_\lambda\subset C_\lambda\otimes R_{\mathbb C}.
$$
由于联合李代数的其余直和因子在 $W$ 上均平凡，$C_\lambda$ 的圆权为零。$\mathfrak a$ 又在 $R$ 上平凡，故 $B_\lambda$ 由剩余圆作用保持。
该处每个非零权重向量若权为 $u$，则 $P_\ell$ 中同时出现 $u+\ell$ 与 $u-\ell$。故 $|u|+\ell\le j-2c$。取系数得到的 $R_\ell$ 只用这些 $u$，遂得 (1)。

## 三　合计支撑

由 [340](./340-correlated-generalized.zh.md)，$W_\ell$ 所需的支撑余维至少为 $(a-\ell)/2$。对同一张 $Z$ 用广义猜想和 (1)，得 $R_\ell$ 的支撑余维至少为 $(b-j+2c+\ell)/2$。若后一数为负，取全空间即可。各式都是整数，因为 $a\equiv\ell$、$a+b\equiv j$ 模二。将它们作外积再经实际对应，所得支撑余维至少为
$$
                \frac{a-\ell}2+\frac{b-j+2c+\ell}2
                          +\frac{j-a-b}2=c .
$$
合并各项并取有理类即得正向。反向从 $Z$ 拉回再沿 $D'$ 的一点限制；后者由次数零的实际对应实现，按 338 的移动公式保支撑余维。

因此，若给定辅助积满足广义猜想，即使把各辅助簇专门选在与某份五次的二维块相联的位置，也无需另给一份全幂假设。这里没有对一般辅助簇无条件断言广义猜想。
