# 247　不用控制任何纤维的奇次群，直接从修正高度的符号制造除子支撑

工作手证。[244](./244-moving-correction.md) 的 $\kappa_\alpha$ 还有直接的几何含义。现在不要求有效相邻型数小，不经正规函数的延拓或秩判据。

沿用其 $X,h,m=2p-1$，取光滑连通射影曲线 $T$，在 $X\times T$ 上给一族逐点为有效真除子的 Cartier 除子 $Y$，允许总空间奇异、非约化。写
$$
  [Y]=h+\eta+n t,\qquad
  t=[\text{一点}]\in H^2(T),\quad
  \eta=\sum_i a_i\boxtimes b_i,\qquad I_{ij}=\int_T b_i b_j .
$$
这里省略来自单侧的拉回，$h$ 丰沛。取有理本原霍奇类 $\alpha\in H^{2p}(X)$，$h\alpha=0$。令
$$
  v_i=L_h^{-1}(\alpha a_i),\quad
  w=\sum_i v_i\boxtimes b_i,\quad
  b_\alpha=n\alpha+\sum_{i,j}I_{ij}\,v_i a_j,\quad
  d_\alpha=(-1)^p\left(n\int_X\alpha^2+
                     \sum_{i,j} I_{ij}\int_X h v_i v_j\right).
$$
特别 $d_\alpha=(-1)^p\int_T\kappa_\alpha$。这些读数都在原簇和一条曲线上计算，$L_h^{-1}$ 只作为上同调线性同构。

**结论。** 若 $d_\alpha<0$，或 $d_\alpha=0$ 且 $b_\alpha\ne0$，则在下列至多三份指定支撑之一，$\alpha$ 的限制必非零。

* 任意预先选出的一枚成员 $Y_{t_0}$。
* 取 $X\times T$ 上表示 $\eta$ 的线丛，写成两个很丰沛线丛之差。分别任取它们的一张不含任何 $Y$ 分量的超平面截面 $H_+,H_-$。用 $Y\cap H_\pm$ 的像 $Z_\pm\subset X$ 作另两份支撑。

三者均为真闭代数集，后两者因 $Y$ 维数为 $2p$。线丛可直接从 $\mathcal O(Y)$ 消去两侧因子得到。若 $Y_{t_0}$ 选成光滑成员，则已由弱 Lefschetz 及本原性知道它不检出，故只需后两份。$\dim X=4$ 时从成功检测的分量解消上取除子或常数，即可给一枚与 $\alpha$ 非正交的真正代数循环。

## 一　直接在总空间上取本原类

反设三处限制均零。在 $X\times T$ 上取
$$
                      z=\alpha-w .
$$
这是有理 $(p,p)$ 类，因为 $\eta$ 是 $(1,1)$，先乘 $\alpha$、再在 $X$ 槽用逆 Lefschetz，型别各自保持。按杯积直接有
$$
                (h+t)z=\alpha(t-\eta).
$$
把它限制到 $Y$ 的任何约化不可约分量 $S$ 后都是零。确实 $t$ 可用指定纤维，$\eta$ 可用 $H_+-H_-$，三者在 $S$ 上的截面都不含整个 $S$，纤维一项还利用了相对有效除子族无垂直分量。在支撑为 $S\cap H$ 的第一陈类与 $\alpha|_S$ 相乘时，乘法只读 $\alpha$ 在该交上的限制。具体可用 $H^*(S,S\setminus(S\cap H))$，将 $\alpha$ 在交的一个邻域内置零，因可同时三角剖分并取向它收缩的邻域，随后用相对杯积即可。不需要 $S$ 光滑。

记 $z_S$ 为 $z$ 在 $IH^{2p}(S,\mathbb Q)$ 的像。它是有理霍奇类，且对丰沛 $h+t$ 本原。这里用到下述标准事实。

1. 普通上同调到交上同调的自然映射保持霍奇结构，与普通上同调杯积的模作用相容。其像的配对由普通杯积在 $S$ 基本类上取值。后者也可由自然箭头 $\mathbb Q_S\to IC_S$ 及其对偶看出（$IC_S$ 在光滑处归一到零次）。复合到对偶复形的箭头在光滑处就是定向基本类，因是最高维同调类，在全空间已唯一。
2. 对此交上同调像使用射影簇的 Hodge–Riemann 双线性关系。可参 [de Cataldo–Migliorini，定理 2.2.3](https://www.math.stonybrook.edu/~mde/MyPublishedPapers/HTAMAnnENS.pdf#page=10)。不对解消上丰沛类的半正拉回直接套用定号定理。

所以 $(-1)^p\int_S z^2\ge0$，等号时 $z_S=0$。本论证在等号时只需 $z_S$ 与全部普通类配对均零，不必声称普通奇异上同调自身完美。

## 二　为什么是这组数

沿全部 $S$ 取重数加权，在 $X\times T$ 上按 Künneth 规则计算
$$
 \begin{aligned}
   \int_Y w^2&=-\sum_{i,j} I_{ij}\int_X h v_i v_j,\\
   \int_Y\alpha w&=-\sum_{i,j} I_{ij}\int_X \alpha v_i a_j
                      =-\sum_{i,j} I_{ij}\int_X h v_i v_j.
 \end{aligned}
$$
两行相同是因为先把 $b_i$ 越过下一枚奇数次向量，再代入 $h v_j=\alpha a_j$。于是
$$
       (-1)^p\int_Y z^2=d_\alpha,\qquad
                  (\operatorname{pr}_X)_*(z[Y])=b_\alpha .
$$
前者非负，等号迫使每个 $z_S$ 为零。故等号时与每个来自 $X$ 的互补次普通类配对均为零，得到 $b_\alpha=0$。从而两种检验分别得证。

## 三　每个原成员都不检出，修正却真能给出检出的例子

取 $X=\mathbf P^1\times E$，$E$ 为椭圆曲线，$T=E$。仍写 $u,w_E$ 为两侧的次数一点类。取次数 $d\ge2$ 的态射 $\lambda:E\to\mathbf P^1$。令 $Y_t$ 是 $x\mapsto\lambda(x+t)$ 的图。于是
$$
    h=u+d w_E,\qquad \alpha=u-d w_E,\qquad n=d .
$$
每个成员都是光滑椭圆曲线，且 $\alpha$ 在它上面的限制都为零。经 $Y=E\times T$ 的图坐标，$\alpha|_Y$ 是
$d(\operatorname{add}^*w_E-w_E)=d t+\eta$。$L_h^{-1}(\alpha a)=a$ 对全部 $a\in H^1(E)$ 成立，故 $w|_Y=\eta$。因此
$$
             z|_Y=d t,\qquad d_\alpha=0,\qquad b_\alpha=d h\ne0 .
$$
这迫使任意一组上述 $Z_+,Z_-$ 中有至少一份真实检出，虽然原除子族没有任何一份成功。直接核查时，
$\int_Y\alpha\eta=\int_Y\eta^2=-2d^2$，也是非零的。

得到的支撑来自新截出的闭集，且所用的超平面可在原簇与一条曲线的乘积中事先指定。该例用已知代数类校验临界等号，并不保证任一原簇都有这样的检出族。
