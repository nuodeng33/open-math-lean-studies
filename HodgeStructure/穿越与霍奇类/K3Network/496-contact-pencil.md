# 用一条超椭圆曲线的两点差精确读回全部阶数

承 [495](./495-contact-transfer.md)。假定 $Q,Q'$ 光滑横截，且取同时对角的式子
$$
                  q(x)=\sum_{i=1}^{2r+2} x_i^2,\qquad
                 q'(x)=\sum_{i=1}^{2r+2} d_i x_i^2
$$
其中 $d_i$ 互异非零。任意这类 $d_i$ 都给光滑横截，因为若两个梯度相关，$x$ 至多只有一枚坐标非零，不会给 $Q$ 上的点。取
$$
       C:\ w^2=\prod_i(t-d_i)
$$
的光滑射影模型，记 $p_+,p_-$ 为无穷上的两枚点，属为 $r$。

**整式。** 有两个方向的整系数代数对应，在
$\mathrm{CH}_0(C)$ 与 $\mathrm{CH}_{2r}(D)$ 之间把
$$
                  [p_+]-[p_-]\quad\longleftrightarrow\quad
               [z_+\times Q]-[z_-\times Q]
$$
互相精确地取回。特别两枚群元素具有同一阶。二次铅笔与该曲线的经典联系见 [Debarre，Periods，第 4 页](https://perso.imj-prg.fr/olivier-debarre/wp-content/uploads/debarre-pub/Periods-MSRInotes2.pdf#page=4)。以下直接在 Chow 群上给出所需映射及其单位系数，不需要选定中间 Jacobian 的主极化同构。

## 一　所有平面在同一个光滑总空间比较

记 $P=\mathbf P(V)$，以 $\sigma:\mathcal Y\to P$ 表沿 $B=Q\cap Q'$ 的吹起。它是铅笔 $tq-q'$ 的总关联，因两式为正则列。取例外
$$
                j:G=B\times\mathbf P^1\hookrightarrow\mathcal Y,
                          \qquad\pi:G\to B .
$$
光滑纤维 $i:Q\hookrightarrow\mathcal Y$ 在 $t=\infty$ 上，与 $G$ 沿 $B$ 横交。
$$
                 \sigma_*i_*\eta=0,\qquad
                      \pi_*j^! i_*\eta=\eta|_B .
$$
第一式在射影空间中取两族之差即得。第二式由纤维横交给出。于是用同一份余维二吹起公式得
$$
                         i_*\eta=-j_*\pi^*(\eta|_B).
                                                                    \tag{1}
$$
这给出 $i_*\eta$ 与 $\eta|_B$ 的两个方向，均没有分母。

## 二　铅笔上的一张平面丛

令 $P_0(t)=\prod_i(t-d_i)$。取固定维数 $r$ 的向量空间
$$
    U=\left\{\left(
          \frac{a(d_i)}{\sqrt{P_0'(d_i)}}\right)_{i=1}^{2r+2}:
                             \deg a<r\right\}\subset V .
$$
它在整条铅笔上迷向，因为次数至多 $2r$ 的多项式 $b$ 满足 $\sum b(d_i)/P_0'(d_i)=0$，由 Lagrange 插值最高项得出。而 $a(t)^2$ 与 $ta(t)^2$ 次数均不超过此界。每枚奇异二次型的根基是一个坐标轴，均不在 $U$ 中，所以 $U^\perp/U$ 在整条线上为秩二丛。取其中迷向线，恰等价于求一份包含 $U$ 的 $(r+1)$ 维迷向空间。

在光滑纤维上，这两条线的分裂域由二次型行列式开根给出。确实泛点上分出配合 $U$ 的 $r$ 份双曲空间，只差一枚常数倍与基变换的平方。故该域为 $\mathbf C(C)$。向 Grassmannian 取有理图，由 $C$ 为光滑曲线可整体延拓。过任一开部光滑值两份极大平面相异，因为所取二元二次式的零线给出有限平展二盖，且在泛点与 $C$ 的该盖相同。两份极大平面相交于 $\mathbf P(U)$，所以为两族各一。

令 $\mathcal P$ 为这张 $C$ 上的射影 $r$ 平面丛，$g:\mathcal P\to C$，$\rho:\mathcal P\to\mathcal Y$ 由上述关联给出。定好 $p_\pm$ 的次序，则
$$
             \rho_*g^*([p_+]-[p_-])=i_*\eta .
$$
反向用 $g_*\rho^*$。先将 $i_*\eta$ 拉回到 $\mathcal P$，可先取两个位于 $p_\pm$ 的纤维，再限制 $\eta$。确实参数二盖在无穷平展，$g$ 光滑，这两个纤维就是 $i$ 的横截逆像。以 Cartesian 图中 Cartier 拉回与运作类的投影公式即知每份出现一次。在两份平面上积分 $\eta$ 分别为 $\pm(-1)^r$。因此
$$
                  g_*\rho^* i_*\eta=(-1)^r([p_+]-[p_-]).
$$
与 (1) 和 495 合成即得两向整式。
