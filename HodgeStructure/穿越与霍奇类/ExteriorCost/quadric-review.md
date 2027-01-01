# 四维光滑二次曲面切片的独立复核

设 $Q=Q^4\subset\mathbb P^5$ 光滑，$D=Q^3$ 为光滑超平面截面。$X$ 为任意光滑射影簇，$Y=X\times D\subset W=X\times Q$，均在复数域上。假定一份 $mY$ 上实际丛 $F$，秩固定，$\mathrm{ch}(F|_{\{x\}\times D})=\operatorname{rk}F$。以下仅复核消失界到代数性的逻辑。对 $\overline{\mathbb Q}$ 外输入绝对提升是否存在，本文不加断言。

## 一　两族之差未在系数限制中消失

写 $\eta$ 为两族平面类之差。两枚一般同族平面交于一点，异族一般不交，故 $\eta^2=2[\mathrm{pt}]$。超平面反射固定 $D$，交换两族，故 $\eta|_D$ 在 $D$ 的普通上同调为零。使用环境微分层的**系数限制**却保留了它，因
$$
                 H^2(Q,\Omega_Q^2(-1))=0 .
$$
这里不能仅根据负扭 Kodaira–Nakano 越过中间次数。可用两行余法列
$$
\begin{aligned}
0&\to\Omega_Q^1(-3)\to\Omega_{\mathbb P^5}^2(-1)|_Q
                    \to\Omega_Q^2(-1)\to0,\\
0&\to\mathcal O_Q(-5)\to\Omega_{\mathbb P^5}^1(-3)|_Q
                    \to\Omega_Q^1(-3)\to0 .
\end{aligned}
$$
第一行中项用 Euler 外幂列及其扭 $-2$ 的列即知无上同调。第二行中项在三次无上同调，由 $\mathcal O_Q(-4)^{\oplus6}\to\mathcal O_Q(-3)$ 和线丛消失得到。该行首箭头在四次上单射，因 Serre 对偶后是
$$
 H^0(Q,T_{\mathbb P^5}(-1)|_Q)\longrightarrow H^0(Q,\mathcal O_Q(1)).
$$
这恰是二次方程的非退化极化矩阵。故 $H^3(Q,\Omega_Q^1(-3))=0$，从而目标成立。

## 二　逐纤维到相对代数化

选定一条光滑线性截锥曲线 $C\subset D$，包含它的光滑超平面曲面 $U\subset D$ 可由对偶二次型取到。对每个 $x$ 分别用[三维截面](./fixed-threefold.md)和[固定曲线](./fixed-curve.md)第一节，令 $b=1+\max_x h^0(C,F_{x}|_C)$。则
$$
 H^i(D,\operatorname{End}F_{x}(-j))=0\quad
                  (i=0,1,2,\ j\ge A b^4)
$$
的 $A$ 与 $m,x$ 无关。这里 $F_x=F|_{\{x\}\times D}$。二次正是原证明，一次由其中三维到曲面负扭限制的估计在 $j\gg b^2$ 时为零，零次在 $j\gg b$ 已为零。标量项用线丛消失。$A$ 允许依赖预定秩。

投影 $\pi:Y\to X$ 光滑射影，带扭层局部自由，故导出换底与纤维消失给 $R^i\pi_*=0$ 对 $i\le2$ 成立。具体可在每个闭点取导出直像的局部最小自由复形，张上剩余域后微分为零，在前三个位置都没有项。再由 Leray 有绝对二次障碍群为零。于是 $m\ge A b^4$ 时从给定实际丛附同构逐阶提升，得到沿 $Y$ 的形式丛。

可直接用 [SGA 2 XII 3.1 及 3.4](https://grothendiecksga.com/read/sga2/en/XII-3.html)。该定理明确允许相对射影态射，取底为 $X$。$\mathcal O_Q(1)$ 拉回后相对丰沛，形式丛局部自由并对 $X$ 平坦，纤维上超平面方程正则，纤维上约化限制在闭点深度三，$X$ 本身有丰沛线丛。因而得 $W$ 上相干层，在 $Y$ 的某个开邻域局部自由。这里无需另行要求 $\mathcal O_W(Y)$ 绝对丰沛。

若用直接像法，固定扭数下零、一次的逆系均在远端同构，因对 $F_x$ 本身的充分负扭在零到二次有相对消失。所得 $N_t=\lim R^1\pi_*F_j(t)$ 的 $s:N_{t-1}\to N_t$ 在大 $t$ 满射，因 $R^1\pi_*F_1(t)=0$。这给一列同一凝聚层的商，核递增，故终为同构。于是 $M_t=\lim\pi_*F_j(t)$ 到 $\pi_*F_1(t)$ 在大 $t$ 满射，乘法生成和核的同一论证也可按上述 SGA 定理完成。

## 三　取回有理代数类

用 $W$ 光滑把相干层作有限丛消解，记所得整虚类为 $\beta$。若普通读数在 $H^p(X,\Omega_X^p)\otimes H^2(D,\Omega_Q^2|_D)$ 上为 $e\otimes\eta_{\rm coeff}$ 或其加上反射不变项，第一节的单射和正交性给出
$$
                e=\tfrac12\,\pi_{X*}
                  \left(\mathrm{ch}_{p+2}(\beta)\cup\pi_Q^*\eta\right).
$$
右侧有理代数。若读数原来带有非零有理倍率，可同除。只在给定每层丛的约化陈类条件下得到四次方根阈值，尚未由此推出品种无关的有理方向上界。
