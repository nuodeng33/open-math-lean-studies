# 将乘积上的迹按每一份因子的链复形精确分离

接 [207](./207-product-activation.md) 和 [208](./208-level-cost.md)。为了控制一个位置只分到一次时的非代数贡献，这里给另一个严格保留次数的办法。以下完全用普通丛上的 Dolbeault 代数，因而单槽没有负内部次数。

## 一　每次变形的有限链

仍先补上常值丛到 $P_0=\boxtimes_i F_i$。令
$$
  B_i=\mathcal A^{0,*}(X_i,\operatorname{End} F_i),\quad
  A_i=\operatorname{End}_{X_i}F_i,\quad
                           B'=\bigotimes_i B_i .
$$
用 $d=\bar\partial$，无任何消解的内部微分。按 208 对 $B_i$ 取同样过滤，即第零层是 $A_i$，正层 $l$ 是好截断 $\tau_{\le l} B_i$。张量上次数相加。207 第三节在此可原样用。用光滑换基后可写
$$
    D=d+\gamma,\qquad U=N,\qquad
       d\gamma+\gamma^2=0,\quad dU+\gamma U-U\gamma=0,
$$
其系数属于 $B'$，$\gamma$ 的常数项为零，$\gamma_j,U_j$ 的过滤次数均至多 $j$。此时 $U_j$ 可直接归纳，它与 $B'$ 中所取原像的差是闭的零次元，已经在 $\bigotimes A_i$，无需用负次同伦。

取通常未正规化 Hochschild 链，沿长度作直和。对齐次元写
$$
 x=a_0[a_1|\cdots|a_k],\qquad \epsilon_i=|a_0|+\sum_{h=1}^i(|a_h|-1),
$$
总次数 $\epsilon_k$。微分用下方符号。内部微分在首位取 $d$，在第 $i\ge1$ 位取 $-(-1)^{\epsilon_{i-1}}d$。长度减少一的 $b$ 在 $k>0$ 分别取
$$
 \begin{array}{ll}
  a_0 a_1[a_2|\cdots|a_k] & -(-1)^{|a_0|},\\
  a_0[\cdots|a_i a_{i+1}|\cdots] & (-1)^{\epsilon_{i-1}+|a_i|},\quad 1\le i<k,\\
  a_k a_0[a_1|\cdots|a_{k-1}] &(-1)^{(|a_k|-1)\epsilon_{k-1}} .
 \end{array}
$$
这是将非首位置降一次的普通全复形。具体从未移动的单纯链约定，即内部 $d$ 加 $(-1)^{\sum |a_i|}$ 乘单纯边界，按 $(-1)^{k+\sum_{i=1}^k i|a_i|}$ 共轭就得到这些符号。

在此约定中
$$
                           Z=\sum_{k=0}^{m-1} U[\gamma|\cdots|\gamma]
$$
每项有 $k$ 个 $\gamma$，总次数零，模 $w^m$ 为闭链。首尾给 $dU-U\gamma+\gamma U$，内部给 $-d\gamma-\gamma^2$。特别 $Z_j=[w^j]Z$ 是有限闭链，沿一切字母及位置相加的过滤次数仍至多 $j$。用 $C(B_i)_{\le l}$ 表示单槽 Hochschild 链上按全部字母次数相加取到 $l$ 的子复形。

## 二　直接用微分形式验证链映射

取丛的 Chern 联络的 $(1,0)$ 部 $\nabla$，令 $R=[d,\nabla]$。对每个非负整数 $p$ 定义
$$
 \Phi_p(x)=\frac1{p!}
    \sum_{l_0+\cdots+l_k=p-k}
       \operatorname{tr}(a_0 R^{l_0}(\nabla a_1)R^{l_1}\cdots
                                    (\nabla a_k)R^{l_k}) .              \tag{1}
$$
空和为零。这里按总形式次数取协变微分与分次迹，省略统一的 Tate 常数。所得双次数为 $(p,p+\epsilon_k)$，满足
$$
                    \bar\partial\Phi_p(x)=\Phi_p((d_{\rm int}+b)x).
$$
确实 $d R=0$，$d\nabla a_i=R a_i-a_i R-\nabla d a_i$。含内部微分部分逐项给出 $d_{\rm int}$。对第 $i$ 个非首位，其余项按相邻两枚曲率幂之和 $t$ 合并，用
$$
           \sum_{u+v=t}R^u(Ra_i-a_iR)R^v=R^{t+1}a_i-a_iR^{t+1}.
$$
将左侧留下的乘积与右侧相邻的乘积合并，正是 $\nabla(a_i a_{i+1})$ 及规定的符号。最左与最右两项给首、尾乘法，末项移到前面时用分次迹。$k=p+1$ 时右边的乘法项亦按 Leibniz 规则成对相消。这证明链映射公式。

在乘积上取各联络之和，则
$$
                   [\Phi_p(Z_j)]=[w^j] C_p(P,N).
$$
因为 $[D,\nabla]=R+\nabla\gamma$，展开第 $p$ 次幂按 $\nabla\gamma$ 的数目分类即为 (1)。不必假设任意 Hochschild 类都有如此的实际表示。

## 三　保留每个位置的链次数

将 $C(B')$ 按未移动的约定看成诸单纯 Hochschild 对象逐层张量的对角。由通常的 Eilenberg–Zilber 定理，Alexander–Whitney 映射到 $\bigotimes_i C(B_i)$，洗牌回去与恒等链同伦。微分分次代数的洗牌符号也见 [Shklyarov 第 2 节](https://arxiv.org/pdf/0710.1937#page=12)。在这里可直接沿单纯方向用经典同伦，因为它由面、退化及其线性组合组成，均与内部微分交换。沿内部次数作通常总化符号调整后仍为同伦。因只用直和，上述同伦在任何有限链上有定义，没有无限谱序列收敛问题。

前向映射不增加过滤次数，因各槽面只作乘积，退化只插单位。回向洗牌对 (1) 严格满足外乘。具体对两份链 $x,y$，先把第二份的首字母越过第一份的全部非首字母，后在保序下洗牌所有非首字母。首字母按普通次数、非首字母按降一次的次数计算交换符号。用 $\nabla a_i$ 代入非首字母后，形式总次数与降一次同奇偶。两份曲率是偶次且在不同因子上交换。将曲率也记作各自的附加字母，在每种洗牌中按 (1) 的所有位置插入，就等于把两份带曲率的字全体保序洗牌。固定两侧长度含曲率分别为 $p_1,p_2$，这样的洗牌共有 $\binom{p_1+p_2}{p_1}$ 份，正好把 $(p_1+p_2)!$ 换成 $p_1!p_2!$。于是
$$
      \Phi_p(\operatorname{sh}(x,y))
                       =\sum_{p_1+p_2=p}\Phi_{p_1}(x)\boxtimes\Phi_{p_2}(y).
$$

最后在各单槽链复形上取投到其总同调的链映射，要求保留诱导过滤。确实在循环上已有商映射，在所有链中逐级选择循环子空间的过滤补空间，将补空间送零即可。这是向零微分复形的拟同构，其张量也仍为拟同构。于是 $Z_j$ 经前向映射后的同调类，可写成若干纯张量类，**每一张量中各单槽类都可由单槽闭链给出**，所需过滤次数 $k_i$ 满足 $\sum k_i\le j$。这里并不要求前向映射本身逐个拆项都已经闭合。

所以原始读数是一批
$$
                \bigotimes_i [\Phi_{p_i}(x_i)],\qquad
                \sum p_i=p,\quad \sum k_i\le j,                      \tag{2}
$$
的线性组合，$x_i\in C(B_i)_{\le k_i}$ 各自为闭链。若取其非零项，内部次数和减去字长就是 $b_i-p_i$，因此 $b_i-p_i\le k_i$。这一方式更强之处在于可以对每个 $x_i$ 独立使用本位置上的全局几何约束。以下只用在 K3 上次数零和一次的闭链中。
