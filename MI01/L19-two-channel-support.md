# L19：双通道曲率支撑，$3<q\le4$ 直接用半幂，$3<q\le6$ 可用三分幂

**核引理。** 取实 $q>3$，$K=q-1$，沿用 [L17](L17-skew-support.md) 记号
$$
 L_q(x,y)=q(x^q+y^q)-(x+y)\frac{x^q-y^q}{x-y},\quad
 W_a(x,y)=(x^a-y^a)(x^{q-a}-y^{q-a})\qquad(x,y\ge0).
$$
对角二者均取零。以下任选一项：

1. $3<q\le4$ 且 $a=q/2$；
2. $3<q\le6$ 且 $a=q/3$；
3. 更一般地，令 $u=q-2a,\ u_0=\sqrt{(q^2-4)/5}$，取
   $\max(1,q-4)\le u\le u_0$；或者 $3<q\le4,\ 0\le u\le4-q$。

则对每个 $0<r<1$，存在 $\alpha,\beta>0$，使
$$
            L_q(x,y)\ge\alpha W_1(x,y)+\beta W_a(x,y)              \tag{1}
$$
在 $x=1,y=r$ 取等并相切。除 $q=4,a=2$ 的恒等式 $(\alpha,\beta)=(2,1)$ 和 $q=5,a=2$ 的恒等式 $(\alpha,\beta)=(2,2)$ 外，$\alpha+\beta<K$，等号恰在对角与两条比为 $r$ 的射线上；正坐标非对角等号处精确二阶接触。系数可由取等及一阶导两式唯一确定。

这是适用于 [L05](L05-three-ray-lower-bound.md) 和 [U04](U04-three-column-curvature.md) 的经典标量核引理。它不要求谱比紧性、维数下界或指数靠近整数。**没有证明**新的全角指数区间：尚须独立给出 $\mathcal W_a$ 的相反比较。

## 1. 取正系数

先在 $x>y>0$ 令 $v=\log(x/y)/2$，把各项同除以 $2(xy)^{q/2}$。与 L17 同记
$$
 F(v)=K\cosh(qv)-\frac{\sinh(Kv)}{\sinh v},\qquad
 G_u(v)=\cosh(qv)-\cosh(uv).
$$
则 $F,G_{q-2},G_u$ 对应 $L_q,W_1,W_a$，三者均正。第 3 项确含前两项：$q/3\le u_0$ 当且仅当 $q\ge3$（在当前指数范围），且 $q/3\ge q-4$ 当且仅当 $q\le6$。所用的 $u$ 均满足 $0\le u<q-2$。

对任意 $v>0$，有
$$
                   \frac{G_u'}{G_u}<\frac{F'}F<
                         \frac{G_{q-2}'}{G_{q-2}} .                 \tag{2}
$$
右侧及 $u=1$ 的左侧来自 L17 §1 的两端严格单调性（无临界点）。$0\le u<1$ 时，$G_u'/G_u$ 随 $u$ 严格增，故 (2) 仍成立。若 $1<u\le u_0$，L17 (4) 得 $F/G_u$ 在充分小正 $v$ 导数正；$u=u_0$ 时改用 L17 (2) 的精确六阶正余量，商与端点的差精确四阶正。任何正临界点都须为严格二阶极小点：L17 §1 的四频变号证明对任一此种临界点都适用。故导数在正半轴上不能有首零点（首零点不可能是严格二阶极小点），左侧成立。

令 $v_*=-\log(r)/2$，在 $v_*$ 求解
$$
 \alpha G_{q-2}+\beta G_u=F,\qquad
 \alpha G'_{q-2}+\beta G'_u=F'.
$$
由 (2)，两个系数唯一且严格正。

## 2. 双切点已耗尽实零点

置 $J=2\sinh(v)\,[F-\alpha G_{q-2}-\beta G_u]$。展开为
$$
\begin{aligned}
 J={}& (K-\alpha-\beta)\sinh((q+1)v)
       +(2\alpha+\beta-q-1)\sinh((q-1)v)\\
    &-\alpha\sinh((q-3)v)
       +\beta\sinh((u+1)v)-\beta\sinh((u-1)v).
\end{aligned}                                                       \tag{3}
$$
它在零至少三重、在 $\pm v_*$ 各至少二重，故实零点至少七个，按重数计。$q=4,u=0$ 及 $q=5,u=1$ 直接核验恒等式。以下排除这两例。

* $\max(1,q-4)\le u\le u_0$ 时，频率次序为
  $q+1>q-1>u+1\ge q-3>u-1\ge0$。最后一项在 $u=1$ 删去。前三项之后是负、负两项，合并同频前，按降频的符号为
  $(\operatorname{sgn}(K-\alpha-\beta),\ \pm,\ +,\ -,\ -)$。
  若 $u+1=q-3$，则 $u>1$ 时末负项仍在；$u=1$ 时 $q=5$，若同频又完全抵消，恒零还需 $K=\alpha+\beta$ 和 $q+1=2\alpha+\beta$，即 $\alpha=\beta=2$。这正是已排除的 $q=5,u=1$ 恒等式。
* $3<q<4,\ 0\le u\le4-q$ 时，次序为
  $q+1>q-1>u+1\ge1-u\ge q-3>0$，符号为
  $(\operatorname{sgn}(K-\alpha-\beta),\ \pm,\ +,\ +,\ -)$。
  同频合并后至少一个正频率项非零：$u=0$ 时 $q-3<1$，$u>0$ 时 $u+1$ 不会抵消。

在非恒等式情形，合并同频与删除零项均不会增加变号次数。若 $K-\alpha-\beta\le0$，正频率变号数最多二，连同负频率（奇函数）最多五，与七个零点矛盾。故首项为正，此时正频率变号次数最多三，连同负频率最多七。由 L17 §1 所述实指数和 Descartes 法则，零点已耗尽。$J$ 在正无穷端严格正，故在 $v>0$ 除 $v_*$ 外严格正，且该根按重数恰为二。单零谱端由 $K-\alpha-\beta>0$ 给严格性；对角及双零由连续性处理。以上证明 (1)。

## 3. 对原极值的精确接口

以 $P$ 为一行投影，$\mathcal W_a(B)=\operatorname{tr}P B^a(I-P)B^{q-a}$，$\mathcal C=\mathcal W_1$。把 (1) 对 $B$ 的谱对以 $\|E_xPE_y\|_2^2$ 为权求和，得
$$
 \mathcal D_q(B)\ge\alpha\mathcal C(B)+\beta\mathcal W_a(B).
$$
若 $H$ 是两正特征值比为 $r$ 的二阶标量参考阵，其上为等号。因此只要
$\mathcal C(B)>\mathcal C(H),\ \mathcal D_q(B)\le\mathcal D_q(H)$，就有
$$
 \mathcal W_a(B)\le \mathcal W_a(H)
      -(\alpha/\beta)\big[\mathcal C(B)-\mathcal C(H)\big]
                         <\mathcal W_a(H).                         \tag{4}
$$
这适用于有三独立标量列外积的下界 $p=2q/(q+1)$ 与上界 $p=2q/(q-1)$ 严格最坏点，分别依 L05 (7)–(8)、U04。特别当 $3<q\le4$，(4) 对 $a=q/2$ 成立，于是 [L18b](L18b-lower-open-window.md) §2 的低指 F/Z 配对若能在某固定该 $q$ 及所需的全部参数上只给出非负证书，即足以排除三射线；此时不必先取强余量和模谱插值。两射线仍需另论。
