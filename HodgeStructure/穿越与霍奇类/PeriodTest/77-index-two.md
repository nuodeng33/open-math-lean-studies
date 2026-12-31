# 这张适应方程的奇底上，通用亏格二曲线的指数精确等于二

沿第 75–76 页。$W_F$ 的奇读数和不可约双截面都是真实的。但是在这张底上，允许重新选择任意多截面，最低正次数仍是二，而且所有次数都为偶。以下为手证。证明给出一个更一般的继承规律，能判断何时把辅助点的选择交给最后方程仍然无法消掉二。

## 1　高维的两个方程不改变阿贝尔扭子能否取得一点

设 $K$ 为特征零域，$P$ 光滑射影几何整，$\dim P=b\ge4$。$A$ 大且 nef，$W\subset P$ 为 $A$ 的两份截面给出的光滑预期余维完全交，非空。则对任一阿贝尔簇的扭子 $\mathcal T/K$，
$$
                \mathcal T(K(W))\ne\varnothing
                  \quad\Longleftrightarrow\quad
                \mathcal T(K(P))\ne\varnothing .                    \tag{1}
$$
右向左可先将有理映射延为态射，再限制。下面给左向右。

在代数闭包上用两方程的 Koszul 列。对任一 $N\in\operatorname{Pic}^0(P)$ 和 $j=1,2$，
$$
                 H^i(P,N\otimes A^{-j})=0 \qquad(i<b),
$$
由 [Kawamata–Viehweg 消失](https://www.iag.uni-hannover.de/fileadmin/iag/homepages/schreieder/BirationalGeometry/Birational-Geometry.pdf#page=74) 及对偶；大且 nef 不受数值平凡扭转影响。故 $H^0(P,N)\to H^0(W,N|_W)$ 同构，$H^1(P,\mathcal O)\to H^1(W,\mathcal O)$ 也同构，后者只用到 $i\le3<b$。尤其 $W$ 几何连通，光滑保证几何整。若 $N|_W$ 平凡，则 $N$ 有非零截面，数值平凡迫使 $N$ 平凡。因此
$\operatorname{Pic}^0(P)\to\operatorname{Pic}^0(W)$
同维且核为零，特征零下为同构。其对偶 $\operatorname{Alb}(W)\to\operatorname{Alb}(P)$ 亦为同构，保留整阿贝尔簇而没有只得到同源。关于对偶可参 [Schnell，第 82 页](https://math.stonybrook.edu/~cschnell/pdf/notes/generic-vanishing.pdf#page=82)。

任一光滑簇到扭子的有理映射可惟一延拓。可在代数闭包上选基点识别为阿贝尔簇，再用 Weil 延拓；也可解消有理映射，逐次沿吹起下降，因射影空间上的映射必常值，见 [相关延拓论证](https://web.math.princeton.edu/~rdobben/doc/Dominating%20varieties%20by%20liftable%20ones.pdf#page=23)。在 $W$ 上给定一份态射，取几何基点并平移其值到原点。由上述 Albanese 同构，它有惟一一份从 $P$ 出发的延拓。去掉平移后，惟一性使这份扭子态射按 Galois 下降到 $K$。得 (1)。若 $P(K)\ne\varnothing$，两侧都等价于 $\mathcal T(K)\ne\varnothing$。

## 2　代回移动二点

取 $K=\mathbb C((\mathbb P^2)^\vee)$ 及通用亏格二曲线 $C_\eta=\pi^{-1}\ell$，令 $\mathcal T=\operatorname{Pic}^1(C_\eta)$。第 52 页给出 $\mathcal T(K)=\varnothing$。所需理由为，通用关联是 $S$ 上射影直线丛，所有线丛在一般曲线上次数均偶。每条直线的逆像都几何整且重数一，由 $\operatorname{Pic}(S)=\mathbb Z h$ 和 $h$ 本原可见。因此 Brauer 核在底的每一除子上留数为零，按纯性与射影平面的 Brauer 群为零即得 Picard 概形的 $K$ 点可由线丛表示。

第 76 页的 $P_\eta$ 维数二十，且有 $K$ 点。第 75 页的 $P_F$ 在通用直线上的纤维 $W$ 正是 $P_\eta$ 上标量丛 $A=e^*L$ 的两份截面的共同零集，因为这时 $\mathcal Q$ 只是 $K$ 上二维向量空间。$A$ 仍大且 nef，因 $e$ 在通纤维上泛有限到像。$W$ 光滑、预期维数十八且非空，由第 75 页的光滑性、支配性与泛光滑性得到。故
$$
    \mathcal T(\mathbb C(W_F))=\mathcal T(K(W))=\varnothing .
$$
任一奇数次零循环都可减去若干份二次极化给一份次数一的线丛，矛盾。另一方面前面已构造出真实不可约双截面。因而这里的指数恰为二。

## 3　一般的筛选规则

若先造任一支配直线参数平面的辅助空间，再用 $\ell=F_E$ 的两条一般高次方程截取，只要通纤维上符合第 1 节的光滑、大且 nef 条件，通用 $\operatorname{Pic}^1$ 的可解性在截取之前和之后完全相同。这使该类构造的关键必须前移到辅助通纤维本身。第 75 页已经打破旧的微分关系，并且强制出现十九维奇异投影，但仍保留了一个阻止奇次数的整数二。这条障碍只针对给定的辅助几何，不排除其它二十槽支撑或原始行列式的有理代数性。
