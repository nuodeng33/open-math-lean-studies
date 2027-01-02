# 去掉零系数十八　一次固定的仿射二盖装入原簇各次 Chow 及全体纯上同调

令 $X$ 为任意 $d_0\ge1$ 维光滑连通复射影簇，令 $H$ 很丰沛。取
$$
             S=X\times\mathbf P^{d_0},\qquad d=2d_0,\qquad
             L=(H\boxtimes\mathcal O(1))^\nu
$$
其中 $\nu$ 是足够高的二的幂。记 $a=c_1(H)$、$z=c_1(\mathcal O(1))$，故 $h=2\nu(a+z)$。这是在开二盖上消掉极化倍数项的一种直接办法，亦可比较 [jets 640](../JetCriteria/640-smooth-all.zh.md) 的整系数全对称盖。这里固定用次数二的盖，允许除二及一次整体移位。

沿[第十](./free-kernel-X.zh.md)至[十七份](./free-kernel-XVII.zh.md)选取 $m\ge N+1$ 的一般行。直接在向量空间中取
$$
   U=\left\{z'\in \ker\!\left(\bigoplus_{i=1}^m\mathbf C^3\to B\right):
                        \prod_i\delta(z'_i)\ne0\right\},
    \qquad Y=\left\{w^2=\prod_i\delta(z'_i)\right\}\to U .
$$
$U$ 是仿射空间中的超面补。$Y$ 光滑连通且有限平展，$\dim Y=3m-N-1$。

## 一　除二后任意幂的整张表

令 $\Lambda=\mathbf Z[1/2]$ 或任一奇数模系数，$\delta_m=m-d-1$。对任意 $b\ge1$、任意光滑复拟射影 $R$，按换层反号的标号集 $I\subseteq[b]$ 分解，有
$$
    \mathrm{CH}^p(Y^b\times R;\Lambda)_I
                  \simeq \mathrm{CH}^{p-\delta_m|I|}(X^I\times R;\Lambda).
                                                                        \tag{1}
$$
在 $I=\varnothing$ 时即为 $R$ 的普通项。每个 $Y$ 只用这同一张盖。若 $I,I'$ 相交，两类相乘给零。若不交，在所用 $X$ 位置和共同 $R$ 上取拉回乘积。这是分次环描述，未声称同一位置可在原余维保乘法。

确实从仿射的 $Y$ 到射影开二盖 $D=\widetilde D_m^0$ 是去零截面的 $\mathcal O(-1)$，把 $z'$ 射影化、$w$ 以次数 $m$ 同时射影化即可。因任一 $\delta(z'_i)$ 在射影底上平凡化 $\mathcal O(2)$，这份线丛的一陈类在 $\Lambda$ 上为零。向量丛的同伦不变性及零截面的局部化说明拉回在所有 Chow 群、任意附乘上为同构。再用第十一份及
$$
       \frac{\mathrm{CH}^*(X\times R;\Lambda)[z]}
                        {(z^{d_0+1},\ 2\nu(a+z))}
                    =\mathrm{CH}^*(X\times R;\Lambda),
$$
取 $z=-a$ 即可，因为 $a^{d_0+1}=0$。逐位置应用得 (1)。正向将原类拉到 $S$ 后用第十份的图推前，逆向沿线丛开部同构取回，再按第七、十份的对应及 $z=-a$。因而这里不需另求任何未知的投影对应。

## 二　Hodge 对应及实际类的检测

对普通有理上同调，$\mathcal O(-1)$ 的穿孔丛在每个次数是从 $D$ 拉来的项及低一次项乘
$$
                           [\delta(z'_1)]/2
$$
的直和。这一单位类在每根穿孔线上积分为一，由 Gysin 正合列即得分裂。第二项在次数 $v$ 权至少 $v+1$，不会进入最低权。用相同代入，得到
$$
             W_vH^v(Y)^-\simeq H^{v-2\delta_m}(X)(-\delta_m).
$$
正号最低权仅在次数零有常数。更具体，$v\le\dim Y-d-2$ 时，第十七份的同构仍可逐项使用，把其中 $m-1$ 维参数环面改成 $m$ 维，额外单位取上式。

全部最低权在 $Y^b\times R$ 上按同一标号 $I$ 与位移 $2\delta_m|I|$ 对应于 $X^I\times R$ 的最低权。这由 Künneth 及光滑簇每个次数的权下界可见。与 (1) 合看，每一槽位对有理代数循环的实际像都双向相同。

特别，对任一 $b\ge1$ 取 $R$ 为点，$X^b$ 的通常有理霍奇猜想等价于 $Y^b$ 的普通上同调最低权中有理霍奇类全部代数。已知 $X^b$ 时，少于 $b$ 份的情形先由取点及拉回来得到。反向只读 $I=[b]$ 这一位置。对一般 $X$ 尚无办法从最低权的保型条件直接产生实现这些类的代数循环。
