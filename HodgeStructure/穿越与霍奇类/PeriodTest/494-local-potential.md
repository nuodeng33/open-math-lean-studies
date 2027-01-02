# 494　任意小的循环邻域内有光滑势，奇异参数上的关联流局部有精确 Hölder 势

$X$ 光滑复射影，已嵌入 $\mathbf P^N$，$1\le p\le\dim X$。取任一光滑闭实 $(p,p)$ 形式 $\omega$。固定 $dd^c=\mathrm i\partial\bar\partial$，其它归一只改非零常数。

## 一　原簇上的局部问题

若 $Y\subset X$ 为维数至多 $p-1$ 的闭代数集，则在 $Y$ 的某个解析开邻域有光滑实 $(p-1,p-1)$ 形式 $\theta$ 满足
$$
                             dd^c\theta=\omega .                        \tag{1}
$$
不要求 $Y$ 光滑，也不需 $\omega$ 代表的类为有理类。

先取开邻域 $U_0$ 使 $\omega$ 在内为 de Rham 正合。这可用 $X$ 与 $Y$ 的相容半代数三角剖分，在其上取退缩到 $Y$ 的邻域，因 $H^{2p}(Y)=0$。再取同次齐次式 $F_1,\ldots,F_m$ 在 $X$ 上恰以 $Y$ 为公共零点。另取同次的一般式 $G_1,\ldots,G_p$，在 $Y$ 上无公共零点。令
$$
        U_i=\{x\in X:\ |F_j(x)|<\epsilon|G_i(x)|\quad\forall j\}.
$$
则 $U=\bigcup_{i=1}^p U_i$ 含 $Y$，且充分小 $\epsilon$ 时 $U\subset U_0$，由紧性即知。

每张及每个非空有限交都是 Stein。事实上先去掉相应的 $G_i=0$，得到仿射簇，再要求有限个正则函数 $F_j/G_i$ 落在开盘，等于在仿射簇与多圆盘的积中取闭图。由 [Cartan 定理 B](https://encyclopediaofmath.org/wiki/Cartan_theorem) 及此 $p$ 张开集的 Leray 覆盖，有 $H^b(U,\Omega^a)=0$ 对 $b\ge p$ 恒成立。

在 $U$ 取 $d\eta=\omega$，将 $\eta$ 按总次数 $2p-1$ 分解。从全纯次数最小的一项开始，若该次数 $j<p$，则此项 $\bar\partial$ 闭且反全纯次数至少 $p$，可取 $\bar\partial$ 原像，再从 $\eta$ 减去该原像的外微分。迭代至只剩全纯次数至少 $p$ 的项。从最高项以共轭消失反向进行，消到只留 $(p,p-1)$ 一项。它 $\partial$ 闭，故按同一消失为 $\partial$ 正合。代回 $d\eta=\omega$，乘常数并取实部得 (1)。

## 二　在 Chow 参数上同时取势

取射影约化纯维参数簇 $M$，允许奇异，给态射
$$
               f:M\to C_{p-1,D}(X),\qquad t\longmapsto Z_t ,
$$
次数 $D\ge1$。令 $\Gamma$ 为关联的基本循环，沿 $M$ 各不可约分量按一般成员的重数取闭包，不加额外竖直项。置
$$
    B_f=(\operatorname{pr}_M)_*
                   \left([\Gamma]\wedge\operatorname{pr}_X^*\omega\right).
$$

固定 $t_0$，在 $Y=|Z_{t_0}|$ 用第一节。对 $t$ 充分近，$Z_t$ 支撑仍在 (1) 的域内。这由 Chow 关联闭且适当可见。取光滑截断可令 $\theta$ 成为 $X$ 上的全局光滑形式，保持 (1) 在这一批循环的共同邻域成立。令
$$
                  b_0(t)=\int_{Z_t}\theta .
$$
则由 [493](./493-cycle-holder.md)，$b_0$ 在任一局部复嵌入的诱导距离下是 $\beta_D=\min(1,2/D)$ 阶 Hölder 函数。因为 $f$ 在每个局部射影图中的坐标都是局部环境全纯函数的限制，缩小后 Lipschitz。

在 $t_0$ 的邻域中有流的等式
$$
                           B_f=dd^c(b_0[M]).                           \tag{2}
$$
确实 $b_0[M]$ 等于以 $\theta$ 代替 $\omega$ 的同一关联积分。可在 $\Gamma$ 各支取解消，在 $M$ 的稠密光滑开部按一般纤维积分和重数得到此式。补集上没有额外项，因为对参数顶次测试形式的积分在解消源上给一份光滑密度，而所忽略的真闭集的原像为零测集。再用 (1) 和适当推前与 $dd^c$ 交换即得 (2)。

若从光滑射影 $\widetilde M$ 到 $M$ 作逐分量解消，同一局部函数 $b_0$ 的复合就是解消底上对应的局部势。该断言直接由循环的积分定义，毋须给一般奇异空间上的流定义解消拉回。
