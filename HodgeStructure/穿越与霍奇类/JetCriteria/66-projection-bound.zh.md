# 所有投影次数共同给出尖锐下界

沿用[第 64 份](./64-integral-period.zh.md)的 $W,T_W,c,a$。取
$$
          r=p-1,\qquad b=a/(1-\zeta)^r=l c/(1-\zeta)^p ,
$$
假设 $2^{l-1}>l^{2(p-1)}$。按[第 65 份](./65-norm-separation.zh.md)，至少一份 $\tau_j$ 有 $|b_j|\ge1$，其中 $b_j=\tau_j b$。

## 1　每一对互补投影都必须支付次数

取任意 $p$ 槽集合 $I$，记补集 $J$。在 $W$ 的一份光滑射影解消 $\widehat W$ 上，令
$$
        f_I,f_J:\widehat W\longrightarrow C^p
$$
为对应投影，次数分别为 $d_I,d_J$，不支配时记零。即 $d_I=\int_W\prod_{i\in I}\theta_i$。

选 $V_j$ 的正交归一全纯基 $u_1,\ldots,u_p$ 和反全纯基 $w_1,\ldots,w_p$，用[第 64 份](./64-integral-period.zh.md)第 2 节的度量。取
$$
    \varphi=\frac1{\sqrt{p!}}\sum_{\rho\in\mathfrak S_p}
               \operatorname{sgn}(\rho)\,
                      u_{\rho(1)}\boxtimes\cdots\boxtimes u_{\rho(p)}
$$
及 $w$ 代替 $u$ 所得 $\psi$。在 $C^p$ 上二者范数均为一。这里全纯顶次形式范数平方为 $i^{p^2}\int \varphi\wedge\overline\varphi$，反全纯形式取共轭，乘积基正交归一。拉回顶次形式的范数平方分别为 $d_I,d_J$，故
$$
    \sqrt{d_I d_J}\ \ge\
    \left|\int_{\widehat W} f_I^*\varphi\wedge f_J^*\psi\right| . \tag{1}
$$

右边每个展开项均只用同一特征槽。$T_W$ 在此是行列式。各置换的符号恰好与交替和里的符号抵消，按 $I,J$ 块顺序换成自然顺序仅给统一符号。全部 $(p!)^2$ 项等值，归一化分母为 $p!$，再用 (2) 的换基体积得
$$
 \left|\int_{\widehat W} f_I^*\varphi\wedge f_J^*\psi\right|
       =p!\frac{l^p|c_j|}{|1-\zeta^j|^p}
       =p!\,l^{p-1}|b_j| .
$$
故每对投影都支配，且
$$
                \sqrt{d_I d_J}\ge p!\,l^{p-1}.                    \tag{2}
$$

## 2　全部不可约子簇的界

对互补对子用算术几何平均不等式，得到
$$
  \boxed{\quad
  \deg_L W=p!h^p\sum_{|I|=p} d_I
    \ \ge\ p!h^p\binom{2p}{p}\,p!l^{p-1}
    =(2p)!\,l^{p-1}h^p .\quad}                                    \tag{3}
$$
若取到等号，则每份 $d_I=p!l^{p-1}$，且对任意 $j$ 应用 (1) 均得 $|b_j|\le1$。所以 $b$ 为单位根，所有 (1) 同时取等号。换言之每一对投影拉回的全纯形式 $f_I^*\varphi,f_J^*\bar\psi$ 都成比例。

[第 63 份](./63-phase-cycles.zh.md)的每份 $W_u$ 总次数恰为 (3) 右端，至少一个不可约分量有非零投影。每个分量次数严格为正，所以整个 $W_u$ 已是单一约化不可约子簇。各份之差生成 $\mathcal D_\mathbb Q$。反过来任何表示非零 $x\in\mathcal D_\mathbb Q$ 的有理线性组合，至少一项有非零投影。这就证明了
$$
                   D_L(x)=(2p)!\,l^{p-1}h^p .
$$

本份下界对所有不可约子簇，不要求已知方程、群不变性、光滑性或来自那一张线性空间。很一般支点只在排除额外霍奇张量时使用。
