# 在一份有界维线性系的一张截面上，用复一阶提升取回原簇的有理代数类

这里给出独立于平坦芽维数、单值固定性与开边界不变性定理的手证。只求复数解，只检一阶。所需的截面参数个数有一个与极化次数、原簇的 Betti 数和边界的次数都无关的上界。几何输入是截面内的循环族。对未经构造的循环族不作存在性断言。

## 1　线性系与输入

设 $X$ 光滑连通复射影，$\dim X=M=2n\ge2$。固定很丰沛线丛 $L$，令 $S_a=H^0(X,L^a)$，$K_a=H^0(X,K_X\otimes L^a)$。在 $S_1$ 取 $N=2n+1$ 个无公共零点的 $x_i$。令 $\Theta_d\subset S_d$ 由下列截面张成，$a_1+a_2+a_3=d$ 且 $a_j$ 相差至多一。
$$
 x_i^d,\qquad x_i^{\lfloor d/2\rfloor}x_j^{\lceil d/2\rceil}\quad(i<j),
 \qquad x_1^{a_1} x_2^{a_2} x_3^{a_3}.
$$
固定任意 $F_0\in S_d$，在仿射参数空间 $A=F_0+\Theta_d$ 考虑 $Y_F=V(F)$。可以取 $F_0=0$。参数维数至多
$$
                           (2n+1)(n+1)+1.                          \tag{1}
$$
若 $F\in\Theta_d$，径向方向可略去。$U\subset A$ 取非空光滑成员开集，以下允许在选测试点前缩小 $U$。

设 $T\to U$ 为次数 $r>0$ 的有限 étale 覆盖。给定 $Y_t$ 中相对维数 $n-1$ 的代数循环族 $Z_t$，有理系数，包含在闭集 $B_t\subset Y_t$ 中，$\dim B_t\le n-1$。记其带支撑基本类为 $\beta_t\in H^M_{B_t}(Y_t,\mathbb Q)$。对测试点 $F$，记
$$
                 E_t=H^M(X,Y_t\setminus B_t;\mathbb Q).
$$
在所用开集上要求带支撑类随平行移动相容，相关群、正合列及向各重合并边界 $B_F^*=\bigcup_{t\mapsto F} B_t$ 的自然映射构成混合霍奇变分。这些条件在一般参数满足，可用相对正规交叉紧化、平坦性与分层取共同开集。还要求循环基本类的限制是给定的纤维类，可由平坦族保证。若测试一张特殊截面，需逐项保留这些条件。

对 $e\in F^n E_{t,\mathbb C}$，记
$$
 \theta_t e(v)=(\nabla_v\widetilde e)_t\bmod F^n,\qquad
                    v\in T_t T\simeq\Theta_d ,
$$
其中 $\widetilde e$ 为任一局部 $F^n$ 截面延伸。因延伸之差在该点为零，此式与选择无关。它是 $F^n$ 的第二基本形式。

**结论。** 对 $d\gg_{X,L}1$，只要在一张 $Y_F$ 的全部 $r$ 份标记上分别有
$$
 \begin{split}
 e_t&\in F^n E_{t,\mathbb C},\\
  e_t&\longmapsto (\lambda,\beta_t)
                   \in H^M(X,\mathbb C)\oplus H^M_{B_t}(Y_t,\mathbb C),\\
             \theta_t e_t&=0 ,
 \end{split}                                                        \tag{2}
$$
其中同一个 $\lambda\in H^{n,n}(X)$，便有 $\lambda$ 是有理代数循环类。甚至无需事先假设 $\lambda$ 有理、本原或其闭截面法函数取零。这里和下文统一选择差映射 $\lambda|_Y-\beta$ 的符号，另一种约定可整体改变循环的符号。所需 $\lambda$ 的代数代表由第 3 节的闭包及射影丛公式给出。

如果 $\lambda\in H^M(X,\mathbb Q)$ 固定，$T$ 不可约，$F$ 为该线性系的很一般参数，则测任一份标记便足够。也可先给出支配 $U$ 的任意有限型代数族，在一点测全部族切向量，见第 4 节。

## 2　原相对群的一阶单射

先去掉边界，令 $E^0_F=H^M(X,Y_F;\mathbb C)$。对 $e^0\in F^n E^0_F$，若 $\theta_F e^0=0$，则 $e^0$ 在 $H^M(X,\mathbb C)$ 中的像只要属于 $H^{n,n}(X)$ 便是零。

确实，用 $H_c^M(X\setminus Y_F)$ 与 $H^M(X\setminus Y_F)$ 的完美对偶。$F^n$ 中的截面对 $F^{n+1}$ 取零。对 $\omega\in K_{nd}$，$\omega/F^n$ 属于后者。沿 $G\in\Theta_d$ 微分时，提升的导数仍在 $F^n$ 的假设给出
$$
                    \left\langle e^0,\frac{G\omega}{F^{n+1}}\right\rangle=0.
                                                                     \tag{3}
$$
微分可用补集内同一紧同调代表局部计算，非零常数 $-n$ 已约去。$d$ 足够大时，$F^n H^M(X\setminus Y_F)$ 由 $\eta/F^{n+1},\ \eta\in K_{(n+1)d}$ 张成。具体可将对数截断从 $j=n$ 起换为 $\Omega_X^j((j-n+1)Y_F)$。在除子坐标中，严格负 Laurent 权的普通项与含 $dz/z$ 的下一项由除以非零权的 Euler 收缩配对。正扭转的高阶上同调由 Serre 消失，顶次由全局形式给出。见本目录相对大平坦芽的对数比较与 [Deligne 的开簇混合霍奇结构](https://www.numdam.org/item/PMIHES_1971__40__5_0/)。

关键是以下满射只要 (1) 中有限个固定方向。
$$
                     \Theta_d\, K_{nd}=K_{(n+1)d}.                  \tag{4}
$$
由无公共零点的 $x_i$ 的 Koszul 复形与 Serre 消失，存在常数 $C_X$ 使 $K_b=\sum x_i K_{b-1}$ 对 $b>C_X$ 成立。故只需证明次数 $k=(n+1)d-C_X$ 的每个 $x_i$ 单项式被上列某份生成元整除。若否，各指数至多 $d-1$，至多一个达到 $\lceil d/2\rceil$，前三个中至少一个至多 $\lceil d/3\rceil-1$。将这一低指数与可能的高指数分开，得
$$
 k\le d-1+(2n-1)(\lceil d/2\rceil-1)+\lceil d/3\rceil-1
                                  <(n+1)d-d/6 .
$$
取 $d>6C_X$ 即矛盾。该证明只要求低次生成，不用截面环为多项式环。

于是 (3) 对整个 $F^n H^M(X\setminus Y_F)$ 成立。特别原像在 $H^M(X)$ 中与 $F^n H^M(X)$ 正交，而 $H^{n,n}(X)$ 上的中次交型非退化。这证明所需消失。更精确地，$\ker(\theta_F|_{F^n E_F^0})=F^{n+1} E_F^0$，正向由上述配对的滤过严格性，反向由 Griffiths 横截性。

## 3　从各份标记的总迹构造一个真实的比较类

用 $p$ 记全仿射关联 $\mathcal Y_A\to X$。因为 $\Theta_d$ 无基点，$p$ 是仿射空间丛。也可以把参数写成 $[s:H]\in\mathbb P(\mathbb C\oplus\Theta_d)$，方程为 $sF_0(x)+H(x)=0$，得到 $X$ 上的一份射影丛 $\overline{\mathcal Y}$。超平面类 $\xi$ 拉自参数空间，在 $s\ne0$ 上为零。

将 $Z_T$ 沿有限映射推至 $\mathcal Y_U$ 再除以 $r$，得到 $\overline Z_U$。取它在 $\overline{\mathcal Y}$ 中逐分量闭包。射影丛公式将其 Chow 类写成
$$
       p^*z_0+\xi\,p^*z_1+\cdots,\qquad z_i\in \mathrm{CH}^{n-i}(X)_{\mathbb Q}.
$$
故 $\lambda'=\operatorname{cl}(z_0)$ 是原簇上一个有理代数类，且
$$
                  p^*\lambda'|_{\mathcal Y_U}=\operatorname{cl}(\overline Z_U).
                                                                     \tag{5}
$$
此处必须有总空间上的等式，单纤维上的等式不够。闭包允许随意添加参数边界上的循环。若 (2) 成立，以下证明将使所得 $\lambda'$ 在上同调里唯一。

对任一闭集 $B\subset Y\subset X$，相对复形是 $R\Gamma(X)\oplus R\Gamma_B(Y)\to R\Gamma(Y)$ 的同伦纤维，箭头是两份限制之差。此式也适用于总空间。由 (5)，
$$
      \big(\operatorname{pr}_X^*\lambda',\
              \operatorname{cl}_{B^*}(\overline Z_U)\big)
$$
在差映射下为零，因而来自 $H^M(X\times U,\mathcal Y_U\setminus B^*)$。两个分量为 $(n,n)$，按混合霍奇结构的滤过严格性，可取 $F^n$ 中的复提升。纤维限制给出平坦且处处属于 $F^n$ 的 $e'$，其一阶检验自动为零。这里直接由几何构造比较提升，无须从 $\lambda$ 的有理性推测法函数的消失。

将 (2) 中各 $e_t$ 经扩大边界的自然映射送入同一 $E_F^*=H^M(X,Y_F\setminus B_F^*)$，取平均，减去 $e'_F$。带支撑分量恰好抵消。又因 $\dim B_F^*\le n-1$，
$$
           H^{M-1}_{B_F^*}(Y_F)=0 .
$$
这由对偶同调次数 $2(M-1)-(M-1)=M-1>2(n-1)$ 立即得到。因此所得差唯一来自一份闭相对提升 $e^0\in F^n E_F^0$，且 $E_F^0$ 到 $E_F^*$ 是滤过严格的单射变分。第二基本形式的自然性给出 $\theta_F e^0=0$。差的绝对分量为 $\lambda-\lambda'$，属于 $H^{n,n}(X)$。第 2 节遂得 $\lambda=\lambda'$。

## 4　很一般点的单份标记与反向核查

固定 $X,L,\lambda$。在给定的代数循环族上，(2) 是滤过代数 de Rham 丛与连接中的线性方程。$\lambda$ 来自固定 $X$，作为复 de Rham 向量是常数，不必假设其坐标为代数数。带支撑的循环类也给出代数截面。例如在相对解消后由 Gysin 基本类取得，或用带支撑的代数 de Rham 循环类。局部可解性由两份矩阵相同秩描述，是 Zariski 可构造条件。故在有限 étale 不可约 $T$ 的一份很一般标记上可解时，存在一个稠密开集可解。其补的像不支配 $U$。移至该开集上全部标记，再用第 3 节。

对于高维参数族，先按光滑变分和循环平坦性分层。要求在给定点检验当前参数层的全部切向量。若可解子集支配 $U$，切出一份不可约一般有限多截面，缩小成有限 étale 覆盖。切向量的限制仍满足 (2)。若希望允许很一般 $F$ 上任意给定的循环，取有理系数的相对 Hilbert 元组，其不可约分量和所需分层总共可数。每一层不可解或可解子集的像均可构造，避开所有不支配的像之闭包即可。这里的检验始终在包含给定点的实际代数参数层上作，不允许逐向任取一批无法共同延伸的假切向量。

若 $\lambda$ 已经有理代数，一份余维 $n$ 的代表与一般 $Y_F$ 适当相交。以交循环为 $Z_F$，以其支撑为边界。原代表的带支撑类经限制给 (5) 及相应平坦 $F^n$ 提升，所以这些真实边界确实能满足 (2)。本页相较于从全局不变量出发，去掉了未知提升的平坦性、有理性、高阶延拓和完整线性系的假设。它尚未给出任意霍奇类都能满足 (2) 的循环族。
