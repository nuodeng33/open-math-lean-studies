# 319　从两端局部指数还原角色，避免把不同的二维单值误接为一份

沿 [318](./318-dwork-transvections.zh.md)。给任意 $M_v\ne0$，取共同平移使 $1\le v_i\le\ell-1$，令 $s=\sum v_i/\ell$。下文将证明
$$
 M_v\simeq M_{v'}\ \text{作为原参数上的单值表示}
      \quad\Longleftrightarrow\quad
 v,v'\ \text{相差排列和共同平移}.                                \tag{1}
$$
反向由坐标置换图直接成立。正向要做一次真正的微分方程消项，再处理从 $\ell$ 次参数覆盖退回时可能出现的整体扭转。

## 一　先做消项

写 $\mathbf1=(1,\dots,1)$，$\theta=t\partial_t$，$\Omega$ 为射影顶式。沿平坦移动的同调类 $\gamma$ 记周期
$$
      I_v(t)=(s-1)!\int_{\gamma}\operatorname{Res}
                                \frac{x^{v-\mathbf1}\Omega}{Q_t^s}.
$$
这一定义对任意正整字且总和为 $\ell$ 的倍数同样适用。由微分及 [Griffiths 降极，见 Doran 等 §2.4](https://www.charlesdoran.net/uploads/6/7/5/1/6751141/44_families_of_quintic_calabi-yau_3-folds_with_discrete_symmetries_2007.pdf#page=14)，
$$
           \partial_t I_v=I_{v+\mathbf1},\qquad
           I_{v+\ell e_i}=(\theta+v_i)I_v .
$$
这里用 $x_i^\ell=x_i\partial_i Q_t+t\prod x_j$，其中导数移到 $x_i x^{v-\mathbf1}$ 上给系数 $v_i$，降极分母由阶乘抵消。把所有位置各做一次给
$$
           \left[\prod_{a=0}^{\ell-1}(\theta-a)
                -t^\ell\prod_i(\theta+v_i)\right]I_v=0 .
$$
令 $C$ 为所有 $\ell-v_i$ 的无重集合，$L=\{0,\ldots,\ell-1\}\setminus C$，$B'$ 为多重集 $(\ell-v_i)_i$ 删去 $C$ 各一份后的余项。则 $|L|=|B'|=\dim M_v$。由
$(\theta-c)t^\ell=t^\ell(\theta+\ell-c)$，上述算子有左因子 $\prod_{c\in C}(\theta-c)$，余算子为
$$
                  P=\prod_{a\in L}(\theta-a)
                         -t^\ell\prod_{b\in B'}(\theta+\ell-b).
$$

需要证 $P I_v$ 自身为零。它在 $t=0$ 全纯且被左因子消去，故只能是各 $t^c$、$c\in C$ 的线性组合。其在 $t^c$ 上的系数仅来自第一项，为 $\prod_{a\in L}(c-a)$ 乘 $I_v$ 的相应系数。由第一式微分，后者为 $I_{v+c\mathbf1}(0)/c!$，在费马点的**完整**对角字符中有一个零位置，故按 318 必为零。因此确有 $P I_v=0$。

## 二　解空间是全份，且知道两个完整谱表

该留数在 $t=0$ 不为零，由 318 的费马基即知。所以取周期给 $M_v^\vee$ 到局部解空间的一枚非零单值态射。删去 $0$ 不减原单值群，故由不可约性此态射单射。$P$ 的阶数恰为 $\dim M_v$，故它在 $t\ne0,\ t^\ell\ne1$ 处给出同构。

以 $z=t^\ell$ 改写，$\theta=\ell z\partial_z$。这是在 $\mathbb P^1_z\setminus\{0,1,\infty\}$ 上的方程。固定 $\zeta=\exp(2\pi i/\ell)$，在 $0,\infty$ 的正向局部单值特征值多重集分别为
$$
                      \{\zeta^a:a\in L\},\qquad
                      \{\zeta^{-b}:b\in B'\}.                         \tag{2}
$$
确实在零处用 $z\partial_z$ 的各阶作伴随一阶系统，常数矩阵特征值为 $a/\ell$。无穷处用 $u=1/z$，把方程乘以 $u$，用 $u\partial_u$ 得特征值 $(\ell-b)/\ell$。这两套矩阵在各自原点全纯。沿半径趋零的正圆周，系数矩阵一致趋于常矩阵乘 $\sqrt{-1}$，所以单值阵趋于常矩阵乘 $2\pi\sqrt{-1}$ 后的指数。各半径的单值阵互共轭，故特征多项式正是极限值。此论证也适用于有重根的情形。

## 三　覆盖上的同构允许一份公共标量

若 (1) 左侧成立，两份 $z$ 方程的解表示限制到 $t^\ell=z$ 的正规子群后不可约同构。因此它们在这个子群上的交织空间是一维。全群在此一维上作用，给一枚经 $\mu_\ell$ 的角色。故两份 $z$ 表示只差这份角色。它在 $0$ 处为某个 $\zeta^e$，在 $\infty$ 处为 $\zeta^{-e}$，在 $1$ 处平凡。

由 (2)，两份 $L$ 的差是一份共同平移 $e$，两份 $B'$ 的差也是同一平移 $e$。$L$ 的补集给出各不同的 $\ell-v_i$，再以 $B'$ 补足重数，即恢复完整多重集。故原标签仅差一份共同平移和排列，证 (1)。对偶表示则把 $v$ 换成 $-v$，因中次交型的特征配对非退化。
