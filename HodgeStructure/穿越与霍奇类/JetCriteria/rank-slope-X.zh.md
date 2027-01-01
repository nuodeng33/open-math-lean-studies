# 闭层的最小不稳定情形　高余维全部读数消失

沿 [IX](./rank-slope-IX.zh.md)，仍假定 $[F_1]=d$ 于整 $K_0(X\times E)$。下面只要求闭层的每个椭圆扭转恰好有一维截面。不约束 $m$ 与秩的大小。

**工作手证。** 若
$$
           h_1(x,L)=1\quad\text{对所有 }x\in X(\mathbb C),\
                                       L\in\operatorname{Pic}^0(E),               \tag{1}
$$
则对每个 $p\ge2$，$F$ 的整个普通 $\operatorname{ch}_{p+1}$ 为零，尤其 $D_j(F)=0$ 对一切 $j<m$。允许 $F$ 是该闭层的任一有限阶实际变形。

## 一　沿椭圆方向反变换，闭层只剩两条线丛

令 $Y=X\times\widehat E$，$K_1=\Psi^{-1}(F_1)$。其两项丛表示在每点都亏秩一，因核与余核维数等于 (1)。故 $\mathcal H^{-1}(K_1)=A,\ \mathcal H^0(K_1)=B$ 均为全局线丛。由 $\det K_1$ 得
$$
                       B=A\otimes\operatorname{pr}_{\widehat E}^*
                                          \mathcal O_{\widehat E}(d\cdot0).
$$
更强地，$[B]-[A]=d[\mathcal O_{X\times\{0\}}]$。在通常第二陈特征比较，$c_1(A)\smile[X\times\{0\}]=0$，故 $A_X=A|_{X\times\{0\}}$ 的有理第一陈类为零。此处整数第一陈类允许有挠。$A_X$ 有平坦酉联络，可直接由 Kähler 的 $\partial\bar\partial$ 引理调平 Hermite 度量。

固定 $x_0$，置 $A_E=A|_{\{x_0\}\times\widehat E}$。按零截面刚化后，$A$ 与 $A_X\boxtimes A_E$ 的差来自态射
$$
                      u:X\longrightarrow\operatorname{Pic}^0(\widehat E)=E
$$
所指定的 Poincaré 线丛 $\mathcal P_u$。这是 Picard 函子的直接性质，也可用沿 $\widehat E$ 的评价及基变换证明刚化后逐根平凡的差丛必平凡。因此 $B$ 具有同一混合因子。将 $K_1$ 张上 $\mathcal P_u^{-1}$ 后，两份上同调层成为
$$
          A_X\boxtimes A_E,\qquad A_X\boxtimes B_E,
          \qquad B_E=A_E(d\cdot0).
$$
由归一化 Poincaré 丛的加法公式，这正对应于在原 $X\times E$ 上按 $x$ 平移 $\pm u(x)$。在 $F$ 的所有层作同一个平移，记新丛为 $G$。平移是代数自同构，故仅须证 $G$ 的高次普通陈特征为零。

把变换后的 $K_1$ 按两份上同调层作截断三角。对任一 $x$，三角在 $\widehat E$ 上分裂，因曲线的线丛之间 $\operatorname{Ext}^2=0$。其正变换是 $G_{1,x}$，两份直和项必都是实际丛。故
$$
                V_+=\Psi(A_E[1]),\qquad
                V_-=\Psi(B_E)
$$
均是 $E$ 上的丛。对整张 $X$ 上的三角作变换，得到
$$
            0\to A_X\boxtimes V_+
                \to G_1\to A_X\boxtimes V_-\to0 .                    \tag{2}
$$
只在每根椭圆纤维上用了分裂，没有要求 (2) 整体分裂。

## 二　把任意阶实际变形放到沿 $X$ 平坦的规范中

先张 $A_X^{-1}$，因它平坦可在最后张回。写
$$
        B_X^\bullet=\bigoplus_i \overline{H^0(X,\Omega_X^i)},
        \qquad V=V_+\oplus V_- .
$$
这里 $B_X^\bullet$ 是实际的反全纯形式代数，微分为零。因 $X$ 光滑射影，全纯形式闭，故 $\partial_X$ 与 $\bar\partial_X$ 都在此代数上为零。包含到 $X$ 的全 Dolbeault 代数为拟同构。

在光滑向量丛 $\operatorname{pr}_E^*V$ 上，考虑以下微分分次代数的包含
$$
 L_{\rm sm}= B_X^\bullet\otimes\mathcal A^{0,\bullet}(E,\operatorname{End}V)
          \ \longrightarrow\
 L_{\rm all}=\mathcal A^{0,\bullet}(X\times E,\operatorname{pr}_E^*\operatorname{End}V).
$$
微分先取直和上的 Dolbeault 微分。此包含在每个矩阵块上都是拟同构，由 Künneth 即见。按 (2) 取光滑分裂，扩张可用 $L_{\rm sm}$ 的右上块一份一次闭形式 $\beta$ 表示，这是扩张类的 Dolbeault 代表。因 $\beta^2=0$，它给出 $G_1\otimes A_X^{-1}$ 的全纯结构。

把两边微分改成 $d_\beta=\bar\partial+[\beta,-]$，仍是拟同构。以左下块、对角、右上块依次赋权 $-1,0,1$，取按权的递降有限过滤。交换子提高一份权，分次上就是已证明的各块拟同构。

$G\otimes A_X^{-1}$ 可光滑地平凡化到其约化丛的常值延拓，逐层用光滑矩阵层分割单位消去变形即可。其全纯结构相对闭层写为
$$
      \gamma\in tL_{\rm all}^1\otimes A_m,\qquad
                       d_\beta\gamma+\gamma^2=0 .
$$
不借助无穷级数收敛，可将 $\gamma$ 经光滑换基移进 $tL_{\rm sm}^1\otimes A_m$。设低于 $k$ 次已在小代数中。第 $k$ 项满足 $d_\beta\gamma_k=-\sum_{i+j=k}\gamma_i\gamma_j$，右端在小代数内，且在大代数内正合。由二次上同调单射可在小代数内先取一个原像，再用一次上同调满射调整，使与 $\gamma_k$ 只差 $d_\beta$ 的一次边界。作 $1+t^k u$ 换基消去该边界而不改低次。归纳至 $m-1$ 即成。

现在沿 $X$ 取常值的 $(1,0)$ 联络，张回 $A_X$ 时使用其平坦联络。因为所有矩阵项的 $X$ 系数都是反全纯形式，联络与总的 Dolbeault 算子交换。于是 $G$ 沿 $X$ 的 Atiyah 类为零。这里给的是沿 $X$ 的全纯相对联络，按适当情形的 GAGA 也可将相对一阶喷射列的分裂送回代数范畴。没有把可能不保代数性的光滑换基当成代数自同构。

## 三　消失与余维一的界限

普通一次微分是 $X$、$E$、$A_m$ 三份之和。$G$ 的普通 Atiyah 类在第一份上为零。另两份分别由一枚局部元生成，所以三份以上的外积为零。于是 $\operatorname{ch}_{p+1}(G)=0$ 对 $p\ge2$ 成立。用平移自同构取回，得到开头所述结论。

这个余维界限不能完全省去。对 $p=1$，$G$ 可能只剩 $E$ 的一形式与 $dt$ 相乘。平移回去，读数便在
$$
                   u^*H^0(E,\Omega_E^1)\smile H^1(X,\mathcal O_X)
$$
里。确实在 Künneth 分解里，需要 $E$ 方向的一份 $(0,1)$ 才会贡献。平移把该份和 $E$ 自身的 $(1,0)$ 都分别变成原类与来自 $X$ 的类之和，一正一负号依平移约定。只有 $E$ 的 $(1,0)$ 改用来自 $X$ 的分量且保留原来 $(0,1)$ 的项才命中。

反向给定任意 $u:X\to E$ 与任意 $\eta\in H^1(X,\mathcal O_X)$，取 $X$ 上平凡线丛的一阶变形 $\mathcal A_t$，变形类为 $\eta$。取
$$
        G=\mathcal A_t\boxtimes\mathcal O_E(o)
                  \oplus\mathcal O_X\boxtimes\mathcal O_E(-o).
$$
在约化层整类为二。按 $u(x)$ 作椭圆平移后所得 $F$ 满足 (1)，它的 $D_1$ 是 $u^*\omega\smile\eta$ 的非零常数倍，$\omega$ 为非零不变微分。

这是因普通第二陈特征的一阶项恰为 $\eta\,dt$ 乘 $c_1(\mathcal O_E(o))$ 的平移拉回，而后者在 $E$ 上是生成 $H^{1,1}$ 的非零类。若 $X=E\times E'$ 为两个不等源椭圆曲线的积，取 $u$ 为第一投影及 $\eta$ 来自 $E'$ 的非零一次类，该交叉项不在复化代数类中，因两因子无非零同态。此例是复数方向，不是贝蒂有理反例。
