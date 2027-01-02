# 三个分歧值一起向一处收缩。新部的两列和一份旧部

沿 [504](./504-third-gap.md)。以下三份证明如何从新部单独取回 $\det H^2(S)^-$ 的实际代数代表，**不要求旧部预先满足霍奇猜想**。方法借鉴 [normal 284–286](../PeriodTest/284-two-components.md) 的二盖退化。这里出现一张椭圆中心，三张旧曲面，三套接触曲线，并须保持两个非实特征和四个额外椭圆位置。

## 一　一份光滑总空间

记 $f:S_0\to\mathbf P^1_u$ 为属二铅笔。取 $E$ 上一份循环三盖 $\pi:E\to\mathbf P^1$，三枚分歧值 $d_1,d_2,d_3$ 均有限，故在无穷有三枚单极点 $e_j$，$j=0,1,2$，按三盖生成元 $\sigma$ 循环排列。在原铅笔任一有限好值 $\tau$，置 $F=f^{-1}(\tau)$。非零小参数 $s$ 时取
$$
                           u=\tau+s\pi(e)
$$
换底得到 $X_s$。总族 $\mathcal X\subset S_0\times E\times\mathbf A^1_s$ 按此式交叉相乘定义，再缩至小盘。它在中心附近光滑，中央纤维为
$$
             X_c=H\ \cup\ B_0\ \cup\ B_1\ \cup\ B_2,\qquad
    H=F\times E,\qquad B_j=S_0\times\{e_j\}.
$$
各 $B_j$ 两两不交，与 $H$ 沿 $F_j=F\times\{e_j\}$ 相交。交处局部用 $x=f-\tau,\ y=1/\pi$ 作两份法参数，方程为 $xy=s$，其余点由各自分量一重光滑可见。两份法丛在 $F_j$ 上皆平凡。$\sigma$ 固定 $S_0$，在 $H$ 上只作用于 $E$；二盖换层 $\iota$ 只作用于 $S_0$。这些自同构在全盘给出。

记
$$
 K=\mathbf Q(\zeta_3),\qquad K_0=H^2(S_0,K)^-,\qquad
                              V=H^1(F,K).
$$
$K_0$ 维数二十二，交型非退化，$V$ 维数四，全为反号。$H^1(S_0)=H^3(S_0)=0$。$F$ 上二次全为正号，故 $K_0$ 限到 $F$ 为零。用 $\chi$ 表一个非平凡三盖特征，$L_\chi=H^1(E,K)_\chi$，$W_\chi=H^2(X_s,K)^{-,\chi}$。

## 二　单个位置的最大非退化部分

在 $B_j$ 上给出三份同一 $\alpha\in K_0$ 的非实 Fourier 系数，即按 $\sigma^*$ 特征为 $\chi$，首项为一。令 $H$ 上为零。另一类在 $H$ 上给出 $V\otimes L_\chi$，在全部 $B_j$ 上给零。两类在交上均限制为零，故由 Mayer–Vietoris 可在 $H^2(X_c,K)$ 取提升，投到所需的二、三盖特征。向邻近纤维特殊化给出
$$
                       D_\chi\simeq K_0\oplus(V\otimes L_\chi)
                  \quad\subset W_\chi ,\qquad \dim D_\chi=26 .
$$
其与共轭侧的配对在旧部是三倍原交型，在中央部是两曲线交型的外积（按杯积换序加号数），两部正交。确实特殊化保持杯积，迹可在中心各个光滑分量相加，因为均为一重。故此处非退化，特别已知每个箭头单射。

普通附近圈的层只有零次、一次，单值在各层平凡，可由 $xy=s$ 的小模型直接看出。所以在二次上 $N=T-1$ 满足 $N^2=0$，其中 $T$ 是单值。它在两特征间的配对下斜伴随，只须将 $T^a=1+aN$ 保交型写出一次项。$N$ 在 $D_\chi$ 上为零，像落在与 $D_{\bar\chi}$ 正交的八维补空间 $U_\chi$ 中。因 $N$ 保有理，两特征上的秩相同，两边像又互相正交，所以各秩至多四。

反向，在 $(-,\chi)$ 档 Mayer–Vietoris 给
$$
                \dim H^2(X_c,K)^{-,\chi}
                 = \dim(V\otimes K^3)_\chi +22+4=30.
$$
的确 $H^1(H)^-$ 是固定于三盖的 $V$，其它分量一次为零；交面二次没有反号。按[局部不变圈定理](https://www.uv.es/gajijo/motivic_aspects_degenerations.pdf#page=7)，此群满到 $\ker(N|_{W_\chi})$。因 $\dim W_\chi=34$，秩正是四。

选基写
$$
   W_\chi=D_\chi\oplus A_\chi\oplus R_\chi,\qquad
      A_\chi,R_\chi\subset U_\chi,\quad
   R_\chi=\operatorname{im}N,\quad N:A_\chi\overset\sim\to R_\chi .
$$
$R_\chi$ 是 $\ker N$ 对共轭侧配对的根基。若改变前述中心提升，其在所有分量上为零的差仍与全部 $\ker N$ 正交，因该核由中心类得到。故 $D_\chi$ 在模 $R_\chi$ 后不受选择影响。这里 $A_\chi,R_\chi$ 均只用作向量子空间，不宣称为邻近纤维的子霍奇结构。
