# 每个余维的原始二次曲面差，由同一既约完全交上的尖点层读出

**工作手证。** 每个 $p\ge2$，令 $X=Q^{2p}$ 为光滑复射影二次超曲面。可取一个既约约化完全交 $Z\subset X$，在 $X$ 上由 $p-1$ 份超平面与一份二次截面给出，及双数层上的完美相干层 $J_X$ 与算子 $U_X$，使
$$
 \mathcal I_ZJ_X=0,\qquad U_X^3=0,\qquad
 \boxed{\quad[\varepsilon] C_p(J_X,U_X)
                     =(-1)^{p+1}(\alpha-\beta).\quad}                \tag{1}
$$
其中 $\alpha,\beta$ 为两族最大线性 $p$ 平面的类。记 $h=c_1(\mathcal O_X(1))$，则
$$
                [Z]=2h^p=2(\alpha+\beta).
$$
故 (1) 是原始整方向，与 $Z$ 内所有同维循环的类线性独立。$p=1$ 已在 [XXIV](./rank-slope-XXIV.zh.md) 给出。这里每个 $p$ 都直接在不可约的 $2p$ 维二次超曲面中构造，不用射影直线外积来改变余维。

## 一　线性锥和两族测试平面

把环境二次空间正交写成
$$
            V=(R\oplus R^\vee)\perp V_4,\qquad
              \dim R=p-1,\qquad \dim V_4=4 ,
$$
前项取自然双曲配对。$Q(V_4)=Q^2$ 采用 XXIV 的两组坐标及其曲线 $C$。在 $X=Q(V)$ 上令 $R^\vee$ 坐标全零，得到以 $\mathbf P(R)$ 为顶、底为 $Q^2$ 的线性锥 $W$。在 $Q^2$ 上 $C$ 的方程为 $(2,2)$ 次，故是 $V_4$ 上的一份二次式的限制。
用同一二次式在 $W$ 上截取 $Z$。它是 $C$ 上的锥。确实在顶点以外是 $C$ 上一个仿射丛，维数 $p$；顶点维数 $p-2$。方程组在光滑 $X$ 上达到所需余维，所以正则，完全交无嵌入分量。因其在稠密开部既约约化，整体亦然。

对任一条直线 $\ell=\mathbf P(L_\ell)\subset Q^2$，取最大线性 $p$ 平面
$$
                       \Pi_\ell=\mathbf P(R^\vee\oplus L_\ell)\subset X .
$$
它避开顶点，与 $W$ 的交正好是 $\ell$。$\Pi_\ell$ 上 $R^\vee$ 的 $p-1$ 个坐标独立地截出这条线，所以当 $\ell$ 与 $C$ 横截、避开尖点时，$\Pi_\ell$ 与 $Z$ 横截于同一批光滑点。令 $\alpha,\beta$ 分别对应 $x$ 固定、$y$ 固定的两条一般直线。所得两张平面确属不同族。可用最大迷向空间的交维奇偶判据，异向的两条直线对应 $L_\ell$ 的交为一维，连同共同 $R^\vee$ 得交维 $p$，与最大迷向维数 $p+1$ 异奇偶。

## 二　让整层算子越过锥顶

用取直线的射影丛约定，取自然满射
$$
     \widetilde W=\mathbf P_{Q^2}
            \big((R\otimes\mathcal O_{Q^2})\oplus\mathcal O_{Q^2}(-1)\big)
            \xrightarrow{g} W\hookrightarrow X ,
                  \qquad q:\widetilde W\longrightarrow Q^2 .
$$
在顶点外 $g$ 是同构，且 $\widetilde Z=q^{-1}(C)$ 映入 $Z$ 是概形意义的事实，因为二次式拉回是 $C$ 方程乘末坐标平方。

将 XXIV 中的 $J,U$ 沿 $q$ 平坦拉回，再张以 $g$ 相对丰沛线丛的充分高幂，记所得层为 $\widetilde J$。使 $\widetilde J$ 与其约化层沿 $g$ 的高次直像全部消失。取普通推前
$$
                     J_X=g_*\widetilde J,\qquad U_X=g_*U
$$
其中第二式隐含前述拉回及同一线丛张量。$U_X^3=0$，由概形分解 $\mathcal I_Z J_X=0$。又 $\widetilde J$ 双数平坦，沿
$0\to\widetilde J_1\xrightarrow{\varepsilon}\widetilde J\to\widetilde J_1\to0$
的长正合列，推前后仍正合，故 $J_X$ 双数平坦。约化环境 $X$ 光滑，逐核消解给出完美性。没有要求 $g$ 在整个锥顶有限，也没有把任意推前层看作平坦。

## 三　交数检验

在 $\Pi_\ell$ 的两个交点附近，$J_X$ 为 $Z_\varepsilon$ 上的丛，附加高扭只是一条线，不改变算子迹。横截使导出限制只剩普通限制。每份双数点模块的第 $p$ 次插入迹为算子迹乘点类，直接在 $\Pi_\ell\simeq\mathbf P^p$ 用 $p$ 份超平面的 Koszul 消解并按普通矩阵作用即可。因此若 $\eta=[\varepsilon] C_p(J_X,U_X)$，则
$$
               \eta\cdot\alpha=-1,\qquad\eta\cdot\beta=1
$$
仍由 XXIV 的两个二次根和给出。

光滑偶维二次超曲面的中次秩二。两族自身与交叉交数依次为 $(1,0)$ 当 $p$ 偶，$(0,1)$ 当 $p$ 奇。也可直接将最大迷向空间取到给定奇偶下的最小交维，向量交维一给一个横截点，交维零给空交。故 $\alpha,\beta$ 是基，$h^p=\alpha+\beta$。所算交数给出 (1)，而 $(\alpha-\beta)\smile h=0$。因为 $Z$ 既约，余维 $p$ 的 $Z$ 内循环只能给 $[Z]$ 的倍数。再允许 $\mathcal O_{Z_\varepsilon}$ 上的标量 $\varepsilon c$，同一支撑就可取遍中次的全部二维复空间。这里普通有理霍奇类的代数性本身早由两族平面给出；新的区分是在指定支撑与给定两阶预算下哪一个方向仍能出现。
