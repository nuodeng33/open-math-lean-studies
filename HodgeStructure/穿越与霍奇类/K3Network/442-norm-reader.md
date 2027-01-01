# 用五次式的范数给出一张具体的底，所有离开典范系的修正都保留在原有序位置上

沿 normal [330](../PeriodTest/330-ninety.md)、[373](../PeriodTest/373-one-node.md)。只在九十个不同临界点各取一次所得的单个有序点 $q$ 做 Zariski 局部构造。用 $b:T\to E$，$\mathcal L=\pi^*\mathcal O_{\mathbf P^1}(1)$，$\deg\mathcal L=3$。在无穷截面之外，$T$ 是 $\mathcal L$ 的全空间，纵坐标 $x$。以 $F$ 表示六次首一方程，其系数取相应 $\mathcal L$ 幂的截面。这里 $R=\{F=0\}$，$X$ 的有限部分用 $w^2=F$。所有局部坐标可在一份含全部九十个底值的开部上取线丛标架。

## 一　平面极式的范数

用真实的四十五个参数取全部首一五次式
$$
 P=x^5+\sum_{j=1}^5 p_j x^{5-j},\qquad
 p_j\in H^0(E,\mathcal L^j),\qquad P_*=\tfrac16 F_x .
$$
$P$ 在 $R$ 上是典范系的开放图。具体由 $b_* \mathcal O_R=\bigoplus_{a=0}^5\mathcal L^{-a}$ 及 $K_R=5H|_R=b^*\mathcal L^5|_R$ 得到，其中 $H$ 为原平面直线。记
$$
                    N_P=\operatorname{Res}_x(F,P)
                            \in H^0(E,\mathcal L^{30}).
$$
$N_{P_*}$ 在 $E$ 上的零为九十枚互异临界值 $\beta_i$，每枚单重。由 $F,F_x$ 在临界点横截及其余根互异可见，也可用这九十个零已穷尽次数。

以下各处 $x_i,\theta_i$ 为第 $i$ 份 $T$ 的纵坐标与底点，在 $T^{90}$ 的局部环中任取正则函数 $d_i$，允许它们同时依赖全部位置。置
$$
    F_i=F(x_i,\theta_i),\qquad r_i=x_i+F_i d_i .
$$
以 $D_{\bf d}$ 记
$$
                  \sum_i\theta_i=0,\qquad P(r_i,\theta_i)=0\quad(1\le i\le90).
                                                        \tag{1}
$$
在标记点取 $P=P_*$。这里可把 $P$ 由 $(x,\theta)$ 唯一正则解回，因为首项固定，剩余四十五份系数在标记点的评价列独立。若一份首项为零的五次式在九十点全消，则在 $R$ 上与 $P_*$ 成比例，由上述直和直读得它为零。

式 (1) 定出 $T^{90}$ 的一张光滑局部闭子簇，维数一百三十四。确实 $\partial r_i/\partial x_j$ 在标记点恰为单位矩阵，且 $P_{*,x}(x_i,\theta_i)\ne0$。带 $P$ 的空间到 $P$ 参数及和为零的有序 $\theta$ 空间在此点平展。此处 $dF_i$ 是各 $d\theta_i$ 的非零倍数，秩八十九。在 (1) 上加 $F_i=0$ 切回原始有序典范系 $Z$。

## 二　总和式与一张平方类精确分离

取 $\omega$ 为 $E$ 的非零不变一次式。由 $\sum \theta_i=0$ 有线丛 $\mathcal L^{30}$ 的截面 $G$ 恰以这些点为零点。因 $\mathcal L$ 是一整组三盖，其三枚点和恒零。可沿参数局部正则取 $G$，例如用满秩子矩阵求一维核。写
$$
 \lambda_i=\omega/dG(\theta_i),\qquad
 u_i=\operatorname{Res}_X
       \left(F(X,\theta_i),\,\frac{P(X,\theta_i)}{X-r_i}\right),\qquad
 B_i=u_i\left(1+\sum_{a=1}^6
                 \frac{\partial_x^a F(x_i,\theta_i)}{a!}\,
                          F_i^{a-1}d_i^a\right).
$$
只用平凡化下的数值。$u_i$ 在标记点非零，因为去掉的一枚根是该处 $F,P_*$ 的唯一公共根且在 $P_*$ 中单重。因而 $B_i$ 也是单位。由范数乘法与留数和，
$$
       N_P(\theta_i)=B_i F_i,\qquad
                     \sum_i \lambda_i B_i F_i=0.                      \tag{2}
$$
另外
$$
               \prod_i\lambda_i\in\mathbf C(D_{\bf d})^{\times2}.
$$
确实在九十枚点上用 $\mathcal L^{15}$ 的截面求值，像恰维四十五，因非零截面的零除子次数仅四十五。任取两截面相乘除 $G$ 再乘 $\omega$，留数和给出像相对 $\operatorname{diag}(\lambda_i)$ 全迷向。用这半维子空间的基补全后直接取行列式即可。平方根为单位，后续也能限制到子片。

## 三　消去中央系上的奇赋值

若全取 $d_i=0$，正是复核组[留数二](../JetCriteria/residue-II.zh.md) 的底，该页证明了在 $Z$ 上所余的 $\prod u_i$ 有奇赋值。以下用真实纵向变动把整个 $Z$ 上的余项消去。与在任意完整关系中校正 $c_i$ 不同，此处仅改变 (1) 的曲面坐标，(2) 的系数全部照原公式取。

在 $Z$ 上把 $u_i$ 的限制记作 $v_i$，与全部 $d_j$ 无关，因为 $r_j=x_j$。在 $Z$ 的标记点局部环，$F_{x,i}=F_x(x_i,\theta_i)$ 生成整个极大理想。在单张 $R$ 上各自都是参数，因为 $F_{xx}\ne0$ 且 $d\theta$ 在此为零，再限制到 $Z$ 即可。因此写
$$
 \frac{\prod_i v_i(q)}{\prod_i v_i}
           =1+\sum_i a_i F_{x,i} .
$$
取 $d_i$ 为 $a_i/(1+\sum_{j<i} a_j F_{x,j})$ 往原有序积局部环的任意提升，则
$$
                   \left.\prod_i B_i\right|_Z=\prod_i v_i(q)
$$
为非零常数。可只用四十五个位置修正，取微分的任意一组列基即可。同理若希望在 $Z$ 上取任一预给单位，其值在 $q$ 为右侧同一常数，便用它替换第一式分子。

于是已在有序位置上给出一张具体的单位表，在真实的典范系及其任意有限厚化上有根。单节点用 normal 374，只须全积，不必逐位置为平方。下一份用一张九十维的代数片进一步减少尚需开方的范围。
