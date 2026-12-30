# 非交换秩怎样进入真实的丛变形，以及一个 Kummer 三维簇

**独立手证。** 在光滑连通复射影簇 $X$ 上固定两个丛 $G,F$，假定
$$
 \operatorname{End}G=\mathbb C,\quad
 \operatorname{Ext}^1(G,G)=0,\quad
 \operatorname{Hom}(G,F)=\operatorname{Hom}(F,G)=0.
$$
这里 $G$ 不限于平凡线丛。令 $P=\operatorname{Ext}^1(G,F), Q=\operatorname{Ext}^1(F,G)$，把所有方向的 Yoneda 乘积一起保留
$$
       B:P\times Q\longrightarrow W=\operatorname{Ext}^2(G,G).
$$
对 $r\ge1,\ q\ge n\ge1$，仍用[前述多参数截断](ARTIN.md) $A_q$、$A_n$、$c_n$。先用常值簇和常值的 $G,F$。对任意中心为 $G^a\oplus F$ 的变形 $E$，记 $\ell_n(E)$ 为 $a$ 减去 $E_n$ 里可同时劈出的 $G_{A_n}$ 份数。

## 一　两阶界

令
$$
 \delta(B)=\max\{\dim P'+\dim Q':P'\subset P,\ Q'\subset Q,\ B(P',Q')=0\}.
$$
则
$$
 \max_E\ell_n(E)=
 \begin{cases}
 \min(a,c_n(\dim P+\dim Q)),& q<2n,\\
 \min(a,c_n\delta(B)),& q\ge2n .
 \end{cases}
$$
极值可要求 $[E]=a[G_{A_q}]+[F_{A_q}]$。设 $\mathcal L\subset\operatorname{Hom}(P,Q^*)$ 为 $B$ 对 $W^*$ 中所有线性泛函的缩并所张成的矩阵空间。则
$$
 \delta(B)=\dim Q+\max_{U\subset P}(\dim U-\dim\mathcal L(U))
          =\dim P+\dim Q-\operatorname{ncrk}\mathcal L .
$$
第一式只需给定 $U$ 后取 $Q'=\mathcal L(U)^\perp$。第二式使用非交换秩的标准子空间表述，参见 [Fortin 与 Reutenauer](https://www.mat.univie.ac.at/~slc/s/s52reut.pdf)，矩形情形也可用零行或零列补成方阵。

## 二　证明

对两份极小自由复形
$$
 C=R\operatorname{Hom}(G_A,E),\qquad D=R\operatorname{Hom}(E,G_A)
$$
分别记第一微分的像为 $U,V$。它们的中央零次空间是两份互相对偶的 $a$ 维空间。一次空间分别为 $P,Q$。如同平凡线丛，$\ell_n\le\mu U_n+\mu V_n$，其中 $U_n,V_n$ 是两个像在 $A_n$ 上的像。此处 $\operatorname{End}(G_{A_n})=A_n$，所以中央劈裂配对的可逆小块确实能提升成劈裂。

取合成诱导的复形链映射
$$
           C\otimes D\to R\operatorname{Hom}(G_A,G_A)
$$
到极小代表上。右端一次模为零，由链映射条件，一次边界和一次闭元的乘积在二次模内严格为零。因此该链映射的 $(1,1)$ 部分 $\widetilde B$ 满足 $\widetilde B(U,V)=0$，且模极大理想正是 $B$。换底相容性可从向量丛及有限仿射覆盖的 Čech 复形上的合成配对直接得到。无需假定 $\widetilde B$ 在整个变形上不变。

现在用[两阶证明](ARTIN.md)中的 $U_n\cap\mathfrak m^n A_n^{\dim P}$ 和 $V_n\cap\mathfrak m^n A_n^{\dim Q}$。它们的维数分别不小于 $\mu U_n,\mu V_n$。若 $q\ge2n$，对任意两个元素取提升，在次数 $2n$ 只会留下 $B$ 作用在两个齐次首项上，结果为零。设两边在分式域上的张成维数为 $p,t$，投影到各自独立的坐标得
$$
                  \mu U_n\le pc_n,\quad \mu V_n\le tc_n .
$$
选同一个复点，使两份系数矩阵的所需非零子式仍然非零。得到维数 $p,t$ 的一对复子空间，$B$ 仍同时为零。因此 $p+t\le\delta(B)$。这个论证还给出更强的两侧分别限制。两侧有损失时，必须存在同一对相容子空间，维数分别足以容纳这些损失。

反向，对任一指定相容子空间对的各基向量，乘遍次数 $n$ 的所有单项式，放入不同的 $G$ 槽位。限制份数总和至多为 $a$。常值族保证这些类能直接作常系数标量扩张且杯积不变，故两步扩张法仍可用。若 $q<2n$，仅由底上系数乘积为零便可同时用全部 $P,Q$。限制到 $A_n$ 后所有选中项仍独立，故可达到上界。

若改变底族而有 $G$ 的提升，上界仍然成立。相反方向要另给保持乘积为零的提升，不直接套用常值族结论。若 $F,G$ 都提升，并且两侧一次 Ext 可自由提升，$q=2n$ 时中央配对为零已经足够，因为其余乘积都多出至少一次。在 $q>2n$ 时这一步需另证。

## 三　标量化信息确有严格损失

取任意复阿贝尔三维簇 $Z$。在全部二挠点吹起得 $\widetilde Z$，再取负一作用的商 $\pi:\widetilde Z\to X$。这是高维 Kummer 构造，见 [Skorobogatov 与 Zarhin 第二节](https://arxiv.org/abs/1612.05993)。局部坐标下负一仅在例外除子的法坐标上取负，故 $X$ 光滑。写
$$
  \pi_*\mathcal O_{\widetilde Z}=\mathcal O_X\oplus L^{-1},
             \qquad L^2=\mathcal O_X(B)
$$
其中 $B$ 是分歧除子在商上的像。每个分支是 $\mathbb P^2$，法丛为 $\mathcal O(-2)$，这是因为拉回分支是对应例外除子的二倍，例外除子法丛为 $\mathcal O(-1)$。故 $L|_B$ 在各分支为 $\mathcal O(-1)$，无任何上同调。乘分歧截面的映射 $L^{-1}\to L$ 对所有上同调是同构。

吹起点不改变结构层上同调及杯积。负一在 $H^j(Z,\mathcal O_Z)=\wedge^j H^1(Z,\mathcal O_Z)$ 上按 $(-1)^j$ 作用。于是 $G=\mathcal O_X,\ F=L^{-1}$ 满足全部假设，且 $P,Q$ 都同构于 $H=H^1(Z,\mathcal O_Z)$，$W=\wedge^2H$。配对成为外积
$$
                         H\times H\longrightarrow\wedge^2H,
$$
因为双覆盖代数中两个负特征层相乘，正是将一个 $L^{-1}$ 经分歧截面送入 $L$ 再缩并。

任意非零标量缩并只给秩二交替型。全部缩并一起则要求两个非零相容子空间恰为同一条线。所以 $\delta(B)=3$，非交换秩是三，单一标量给出的界却是四。特别在 $q\ge2n$ 且 $a\ge3c_n$ 时，两侧截面损失的 Pareto 极值对恰为
$$
                  (3c_n,0),\qquad(c_n,c_n),\qquad(0,3c_n).
$$
中间一对可以真实达到，但永远不能被任一非负非平凡线性权重选为最优。若要求两侧都至少有一些损失，最优损失总数会从 $3c_n$ 下降到 $2c_n$。这里取同一阶，所比较的是两个相反方向的截面损失，与[四次 K3 例子](ARTIN.md)比较同一劈裂数沿两阶截断的做法不同。
