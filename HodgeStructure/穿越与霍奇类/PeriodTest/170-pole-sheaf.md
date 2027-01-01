# 允许余维一真实极点时，把有理性检验移到极点层本身

工作手证。设 $X$ 光滑连通复射影，$Y\subset X$ 约化纯余维 $p\ge1$，取 [168](./168-transverse-lift.md) 的有限正规化 $\pi:\widetilde Y\to Y$、有效 Cartier 除子 $S$、有理函数 $f$ 和 $\mathcal O_Y$ 线性映射
$$
 \theta:\pi_*\mathcal O_{\widetilde Y}\to\pi_*\mathcal O_S,\qquad
                  \theta(y)=fy\bmod\mathcal I_S\quad(y\in\mathcal I_S).
$$
记 $e(f)$ 为该页第一份插入迹在原簇上的普通类，也即 [165](./165-koszul-moments.md) 中系数为 $f$ 乘基本类的带支撑类忘支撑。置
$$
        B=\pi_*\mathcal O_{\widetilde Y},\quad
        I=\pi_*\mathcal I_S,\quad Q=\pi_*\mathcal O_S .
$$
均看作 $X$ 上的相干层。先只取 $f$ 非常值的分量，常值分量单独给代数类。若有多个分量，可把 $\theta$ 限制到所选分量后再投影，它仍满足条件。

**结论。** 若在充分高扭下 $Q$ 的生成框架在普通射影 Quot 概形上是半正规点，则
$$
                 e(f)\text{ 贝蒂有理}\quad\Longrightarrow\quad
                 e(f)\text{ 为有理代数类}.                          \tag{1}
$$
更准确地，$e(f)$ 与所有消去余维 $p$ 代数类的互补有理霍奇类配对为零。这个加强允许先把几份不同表示的读数加成一枚贝蒂有理类，再取回有理循环。条件只检查余维至少 $p+1$ 的极点层 $Q$ 的普通变形，无须原双数丛的约化在 Quot 上半正规。

## 一　用极点线性系制造一份一阶精确静止的族

令 $C=\mathbf P^1$，在零点附近取坐标 $t$，$D=\operatorname{Spec}\mathbb C[t]/t^2\subset C$。考虑两份行列相同的全局箭头，用 $\mathbf P^1$ 的两坐标齐次化
$$
       0\longrightarrow I\boxtimes\mathcal O_C(-1)
       \xrightarrow{\,1-t f\,} B\boxtimes\mathcal O_C
       \longrightarrow\mathcal E\longrightarrow0 .                 \tag{2}
$$
每个参数处第一箭头是层单射，因为各正规分量上的 $f$ 均非常数。故 $\mathcal E$ 在 $C$ 上平坦。还可在 $X\times C$ 上直接看两项为完美对象，任意换底后保持正合。

$\mathcal E$ 在 $D$ 的限制有一份给定的平凡化到 $Q_D$。具体取
$$
              x+t u\longmapsto
                    x|_S+t\big(u|_S+\theta(x)\big).                  \tag{3}
$$
此式对 $(1-tf)(y+t v)$ 给零，故经商因子分解。模 $t$ 诱导同构，两边平坦于双数底，故是同构。式 (3) 固定了下面所用的识别，不能只说两份整类相等。

## 二　在双数和直线之间作相对读数

取 [142](./142-betti-first.md) 的互补有理霍奇类 $\xi$，其消去余维 $p$ 的所有代数类。写 $\lambda=\int_X \xi(-)$。对 $X$ 与参数空间 $T$ 的乘积，取普通陈特征的 $X$ 向 $(p,p)$、$T$ 向一份微分，并沿 $X$ 用 $\lambda$ 收缩。它在度零的读数就是 142 的 $\theta_\lambda\in H^1(T,\Omega_T^1)$。在度一则取值于 $H^0(T,\Omega_T^1)$。这两个取值及其同伦纤维版本均由同一条自然的 Hochschild 迹、普通微分投影及沿固定 $X$ 的 Künneth 分量收缩给出。

具体令 $\mathcal K$ 为 $K(X\times C)\oplus K(X)\to K(X\times D)$ 的差映射同伦纤维。用非连通 $K$ 谱，同时保留 $Y$ 支撑也可。第二分量用从一点的常值拉回。普通微分一侧的同伦纤维为
$$
        \mathcal R=\operatorname{fib}
           \big(R\Gamma(C,\Omega_C^1)\longrightarrow
                                      R\Gamma(D,\Omega_D^1)\big),
$$
因为一点没有相对复数的一次微分。上述读数给
$$
            \Theta:\pi_0\mathcal K\longrightarrow H^1(\mathcal R).
$$
在 $K_1(X\times D)$ 的连接像上，$\Theta$ 先取一次读数，再使用
$$
                H^0(D,\Omega_D^1)=\mathbb C\,dt
                              \ \hookrightarrow H^1(\mathcal R).
                                                                    \tag{4}
$$
这是单射，因为 $H^0(C,\Omega_C^1)=0$。这里没有声称封闭粘合满足 $K$ 理论下降，始终只使用两种同伦纤维间的自然映射。

让 $\mathcal E$ 同 $Q$ 用 (3) 识别，得 $\pi_0\mathcal K$ 的元素。还可先把 $\mathcal E$ 张任意 $\mathcal O_C(h)$，在 $D$ 处按所用仿射图取固定平凡化。下述计算对每个 $h$ 都成立。
$$
         \Theta(\mathcal E(h),Q,\text{式 (3)})
                     =\ \pm\partial\big(\lambda(e(f))\,dt\big),      \tag{5}
$$
其中 $\partial$ 是 (4)。

证明 (5)。扣除
$$
   (B\boxtimes\mathcal O_C(h),B,1)
       -(I\boxtimes\mathcal O_C(h-1),I,1).
$$
两项按乘积自然性均无贡献，因为 $\lambda$ 消去 $B,I$ 的普通第 $p$ 项陈特征。也可直接在同伦纤维内相乘，此处 $1$ 记两份指定的标架，沿 $X$ 的因子始终是常值拉回。

在第一顶点用 (2)，在第二顶点用 $0\to I\to B\to Q\to0$。它们给两份加性同伦，故余项是 $K_1(X\times D\ \mathrm{on}\ Y\times D)$ 中一条闭路的连接像。闭路由同一组三个对象的两条短正合列比较得到。在每个余维 $p$ 分量泛点，$Q$ 消失，$I=B$ 是该分量的剩余域。于是这条闭路就是两枚同构 $1-tf$ 与 $1$ 的差，整体方向可反转。

其带支撑普通一次读数在泛点为
$$
                \pm f\,dt\, [Y]_{\rm loc}.
$$
这是 [165 的 Koszul 计算](./165-koszul-moments.md)，在这里仅用 $Z_i=0$ 与系数单位 $1-t f$ 的对数微分。具体取环境在泛点的任意正规参数和系数域，按正规参数 Koszul 消解，$d\log(1-tf)$ 的 $dt$ 分量为 $-f\,dt$，因 $t\,dt=0$。在所有切向与法向微分中都只有基本类的这份分量。故由带支撑群到各泛点的单射，整条闭路的这份读数忘支撑后为 $\pm e(f)\,dt$。这就得到 (5)。

## 三　由半正规参数消去相对一次读数

取 $n$ 足够大，使 $\mathcal E(n)$ 在 $C$ 上相对全局生成，高次直像为零，零次直像为与换底相容的丛 $V$。括号中的 $n$ 只沿 $X$。再取 $h$ 充分大，使 $V(h)$ 的截面可以在 $D$ 任给，且 $V(h)(-D)$ 全局生成。用 (3) 在 $D$ 上固定 $H^0(Q(n))$ 的常值基，提升到 $V(h)$ 的全局截面，再加入 $V(h)(-D)$ 的全局生成截面。这批向量给全局满射
$$
           W\otimes\mathcal O_X(-n)\boxtimes\mathcal O_C
                           \ \twoheadrightarrow\ \mathcal E(h).
$$
它在 $D$ 上按 (3) 是来自一点的固定满射。故到整个射影 Quot 概形 $R$ 有一份态射 $C\to R$，其在 $D$ 上为常值。这里 $D$ 上的约化识别由满射本身唯一确定，正是 (3)，不是在最后一步任意加的一枚自同构。

所用框架可能含冗余的生成元。若一份恰给 $H^0(Q(n))$ 基的框架是半正规点，添几份冗余元仍是半正规点。确实在原有生成元继续给基的开邻域，新生成元任取为零次直像的截面，给出一份向量丛的总空间。局部与仿射空间乘积保持半正规性。

$C$ 光滑，故 $C\to R$ 经 $R$ 的约化半正规化 $R^{\rm sn}$ 提升。因 $R$ 在所选框架点半正规，该态射在 $D$ 的限制仍是常值。$R^{\rm sn}$ 射影，普遍商仍为一份沿参数平坦的完美族，因原簇光滑。由 142，该族在 $H^1(R^{\rm sn},\Omega^1)$ 中的 $\theta_\lambda$ 为零。将映射 $C\to R^{\rm sn}$、一点到 $R^{\rm sn}$ 及其在 $D$ 上的严格相等一起拉回，得到 $\Theta(\mathcal E(h),Q,\text{式 (3)})=0$。普通微分的同伦纤维是函子性的，这一步无需另选一份双数识别。

由 (5) 和 (4) 得 $\lambda(e(f))=0$。对全部此类 $\lambda$ 使用 [142 第一节](./142-betti-first.md) 的有理霍奇补空间论证，即得 (1)。

这一步把实际极点留在原处。半正规性只要求一份 $Q$ 的参数点；不要求 $Y$ 在其余维一处半正规，也不假设 $f$ 常值。代价是两个分开的条件。系数需有 (1) 之前的线性提升 $\theta$，极点层的生成框架还需半正规。尚不能从任意贝蒂有理霍奇类无条件给出这两者。
