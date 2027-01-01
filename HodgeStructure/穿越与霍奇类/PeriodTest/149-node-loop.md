# 光滑的一参数加上两节点曲线，读数必来自实际循环

临界 $aj=m$ 的手证第一步。记 $X$ 为光滑连通复射影簇，$U\subset\mathbf A^1_\lambda$ 是含零的非空 Zariski 开集，$Y=X\times U$。令 $D$ 为两张 $\mathbf P^1$ 在 $s=0,1$ 两处横截粘合的射影曲线。可将主册 1331 两节点曲线上的坐标作一次分式线性变换。正规化列给 $H^1(D,\mathcal O_D)$ 一维，节点处两个差值取模对角线。用 $s=1$ 的单位差值作基 $v$。

给任意 $\mathcal F\in \operatorname{Perf}(Y\times D)$，在第 $p+1$ 普通陈特征里只留沿 $Y$ 的形式，在 $X$ 上取 $(p,p)$，在 $U$ 上取 $d\lambda$ 并在 $\lambda=0$ 限系数，在 $D$ 上取 $H^1(\mathcal O_D)$。所得写作
$$
                        \rho_p(\mathcal F)\,d\lambda\otimes v .
$$

**手证命题。** $\rho_p(\mathcal F)\in A^p_\mathbb C(X)$。这里没有假设输出贝蒂有理，且参数 $U$ 必须是实际的开曲线。仅在双数上给出一阶变形不满足本页的条件。

## 一　只把 $K$ 类送入正规化的同伦图

记两张分量为 $D_+,D_-$。把 $\mathcal F$ 的限制及两份指定的节点识别送入
$$
 \mathcal K=\operatorname{fib}
   \left(K(Y\times D_+)\oplus K(Y\times D_-)
               \xrightarrow{\delta} K(Y)\oplus K(Y)\right).
$$
$\delta$ 在各节点取两次限制的差。存在自然映射 $K(Y\times D)\to\mathcal K$，用相同复合映射之间的相容同伦即可。**不要求这份映射是等价**，也不把 $K$ 理论当成对任意闭粘合都有下降。

将该图中每个 $K(Y\times S)$ 换成
$$
             R\Gamma(Y\times S,\mathrm{pr}_Y^*\Omega_Y^{p+1})[p+1] .
$$
使用负循环陈特征、忘到 Hochschild、普通微分投影再只取 $Y$ 的形式，给出两图之间的自然变换，参见 136 第一节及主册 1331。这里 $S$ 方向的映射都与恒等 $Y$ 直积，所以保留相对 $S$ 的普通微分相容。新图的同伦纤维正是 $S=D$ 时的值，因结构层正规化正合列张一份局部自由层仍正合。因此 $\rho_p$ 通过 $\pi_0\mathcal K$ 分解。

在每个 $D_\pm$ 上，射影丛公式将限制类唯一写作
$$
        A_\pm +B_\pm\big([\mathcal O(1)]-1\big),\qquad
                               A_\pm,B_\pm\in K_0(Y).
$$
两个 $A_\pm$ 相同，因为限制到节点时均为对应的 $A_\pm$。取 $D$ 上多重次数分别为 $(1,0)$ 与 $(0,1)$ 的两条线丛 $L_\pm$，逐点任选非零粘合。于是可从原类扣除共同 $A$ 的拉回和 $B_\pm\boxtimes([L_\pm]-1)$，在两张分量上都变为零。扣除的类无所需读数，因为在 $Y$ 方向 $L_\pm$ 只有秩。故余类在 $\pi_0\mathcal K$ 中来自两个 $K_1(Y)$ 的边界。由上一段的自然性，它的读数只需计算
$$
 K_1(Y)\longrightarrow H^p(Y,\Omega_Y^{p+1})
            \longrightarrow H^p(X,\Omega_X^p)\,d\lambda|_0 .
$$

## 二　沿光滑曲线取导数

$U$ 在仿射直线中的补为有限个非零点 $c$。沿这些点作 $K$ 理论局部化，边界取值于各份 $K_0(X)$，由正则性及 dévissage。每一份都可用 $(\lambda-c)$ 在从 $X$ 拉回的丛上的标量自同构实现，因其锥正是该点上的原丛。扣去对应有符号组合，余下来自 $K_1(X\times\mathbf A^1)$，由正则簇的同伦不变性即来自 $K_1(X)$。参见 [Weibel 第五章 6、7 节](https://sites.math.rutgers.edu/~weibel/Kbook/Kbook.pdf#page=429)。

后者无 $d\lambda$ 项，前者除去常数因子 $-c$ 后用主册 1331 的节点回读，便是 $-1/c$ 乘原丛的 $\operatorname{ch}_p$。也可直接按外乘和单位的对数微分计算。综上每一项均在 $A^p_\mathbb C(X)$ 内。此证允许任意有限多处被删去的坏参数，只要求零点保留下来。
