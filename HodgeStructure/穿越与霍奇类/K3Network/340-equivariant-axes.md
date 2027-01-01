# 由 Kummer 图标定二十枚切向，含十六个真实局部读数

沿 [339](./339-equivariant-torus.md)。写 $s=a\lrcorner\sigma_S$，用 $q^*\sigma_S=f^*\sigma_B$ 定号。取 339 (1) 的常切向为 $a_B$，每枚二挠点上的箭头为 $\lambda_\alpha q_\alpha$，其中 $q_\alpha$ 是局部坐标 $(x_1,x_2;y_1,y_2)$ 中将 $y-x$ 的 Koszul 顶项送到常数一的二次箭头，目标为反演图。坐标在各点沿平移搬运。则
$$
       a_B\lrcorner \sigma_B=f_*q^*s,\qquad
                    \lambda_\alpha=c(s\cdot R_\alpha)
$$
其中 $c\ne0$ 为一个公用规范常数。它可以在同一枚非零试验上固定，不能为每枚分支任意调节。

## 一　常切向

取 $w$ 本原，$C=\{wb=t\}$，这次 $2t\ne0$。则 $C,-C$ 不交，避开全部二挠点。$\operatorname{Ind}\mathcal O_C$ 的像是普通椭圆曲线 $D=q(f^{-1}C)$ 的结构层，$[D]=m(H_w)$。在源端，十六个固定点项对它全零，$\operatorname{Ext}^2$ 通过 $\Psi$ 识别到 $D$ 正好是普通开部上的下降。具体地取曲线的两张不交小邻域，只在 $C$ 这张比较，$q$ 是辛同构。两边的 $\operatorname{Ext}^2$ 都只剩 $H^1(N)$，标量类在曲线上为零。法读数用辛形式即 $H^1(\Omega^1)$ 上的限制，故
$$
     \int_C a_B\lrcorner\sigma_B=\int_D s
                        =\int_C f_*q^*s.
$$
$H_w$ 张满 $B$ 的 $(1,1)$，配对非退化，第一式成立。

## 二　固定点

取一枚二挠点 $\alpha$ 上正标架的点结构层。它经 $\Psi$ 的像为 $\mathcal O_{R_\alpha}$。确实拉回点的两项 Koszul 的零次同调是例外线的结构层，负一次同调为负号。在点的线性坐标 $x,y$，吹起图 $x=u,y=uv$，负一次同调由 $e_y-v e_x$ 模 $u$ 生成，两枚 Koszul 基均为负号。另一图同理。

在点上，$a_B$ 评价为零，其它十五枚支持不交。$q_\alpha$ 作用于该点结构层给真正的 $\operatorname{Ext}^2$ 生成元。将核箭头限制到 $\{\alpha\}\times B$，两张图都与其横截，原顶项送到一的表示因而变成普通点 Koszul 的顶项送到一。在另一侧 $\operatorname{Ext}^2(\mathcal O_{R_\alpha},\mathcal O_{R_\alpha})$ 仍只剩 $H^1(N_{R_\alpha/S})$，辛形式给出的读数为 $s\cdot R_\alpha$。故第二式的系数非零。十六枚点彼此通过二挠平移转换，保辛形式及全部 Koszul 基，和 $\Psi$ 的核相容，故公用同一常数。

## 三　直接检出整图的反号交点

取 339 的 $\Gamma(R,y)$ 及其反号图。$q_\alpha$ 的作用由前一张图到后一张图，在 $Rx-y=\alpha$ 的**每一连通分量上**都给局部二次生成元，别处为零。事实上卷积后用 $b-Rx+y$ 的两条方程解消，正好从对角 $y_{\rm out}-x_{\rm in}$ 的 Koszul 反拉，反演图位置给 $b+Rx-y$。相交横截，故顶项的一仍为一。反号图到原图同理，两个法向同时变号不改行列式。这里取两支的自然诱导标架。

因而 339 的搬运确实保留十六枚独立曲面方向的全部局部限制。若只在普通开部算图间反号交，漏掉这些项，所得方程不等价于 324 的目标。
