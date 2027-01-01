# 多个对数方向一起实现，需要的最小次数等于整商中所生成的群阶

沿 [213](./213-dlog-field.md)。$L\subseteq\mathbb C$ 为代数闭子域，允许 $L=\mathbb C$。$X_0/L$ 光滑连通射影，$P:W_L\to U_L$ 为任一 $L$ 线性投影，$P$ 亦可取恒等。记
$$
       \Lambda=P(\Gamma), \qquad
       \mathcal J^P_F=(1\otimes P)\mathcal J_F .
$$
取 $r\ge1$ 和 $b_1,\ldots,b_r\in U_L$，令 $F=L(t_1,\ldots,t_r)$ 为纯超越扩域。目标是
$$
                 \xi=\sum_{i=1}^r d\log t_i\otimes b_i.
$$
要求在同一有限扩域 $F'/F$ 内找到一枚**整**类 $\alpha\in K_1(X_{F'})$，使 $\mathcal J^P_{F'}(\alpha)=\xi_{F'}$。允许任意有限扩域，不预设它由开根得到。

**工作定理。** 在加法商 $U_L/\Lambda$ 中令 $G=\langle\bar b_1,\ldots,\bar b_r\rangle$。若 $G$ 无限，则没有这样的扩域。若 $G$ 有限，则
$$
        \boxed{\quad
              \min [F':F]=|G|,\qquad
              |G|\ \bigm|\ [F':F]\ \text{对每一份实现都成立}.
        \quad}                                                       \tag{1}
$$
取极小时只须作可逆的整单项式变换，再对独立参数分别开根；$K_1$ 类只须用单位乘常族的零次类相加。

随后若把 $K_1$ 输入有理化，或直接进入代数闭域，有限分母会被抹掉。这里之所以保留整次数，是要同时测量若干方向所共享或不能共享的扩域。

## 一　一次离散赋值留下两份真实信息

令 $E/L$ 为有限生成域，$R\subset E$ 为本质有限型、分式域为 $E$ 的离散赋值环，含 $L$，留数域为 $\kappa$。取均匀化元 $\pi$。设在 $E$ 上已有
$$
        \mathcal J^P_E(\alpha)=\sum_i d\log f_i\otimes b_i,
        \qquad f_i=\pi^{a_i}u_i,\quad u_i\in R^\times .
$$
则
$$
             \sum_i a_i b_i\in\Lambda,\qquad
        \sum_i d\log\bar u_i\otimes b_i
                       \in\operatorname{im}\mathcal J^P_\kappa .       \tag{2}
$$
第二句保留了继续下一次赋值所需的**整类**。

先解释怎样在不改变 $\pi,\kappa$ 的情况下取得留数域的截面。给 $\kappa/L$ 取超越基，在 $R$ 中任意提升，生成子域 $L_1\subset R$，因任一非零分母的模极大理想值非零。由此 $\kappa/L_1$ 有限可分。以
$$
                 R'=(R\otimes_{L_1}\kappa)_{\mathfrak n}
$$
替换 $R$，其中 $\mathfrak n$ 是向 $\kappa$ 映射 $a\otimes b\mapsto\bar a b$ 的核。此处是 étale 换底后取局部化，故仍是离散赋值环，$\pi$ 仍生成极大理想，留数域仍为 $\kappa$，且现在有指定的 $L$ 线性域截面。下文在 $R'$ 上作检验，原来各 $a_i,\bar u_i$ 均未改变。该辅助换底不进入 (1) 的任何次数计算。

写 $E'=\operatorname{Frac}R'$。用正则概形的[局部化及 dévissage](https://sites.math.rutgers.edu/~weibel/Kbook/Kbook.V.pdf)，取 $\alpha|_{E'}$ 在闭纤维上的边界 $x\in K_0(X_\kappa)$，选符号使乘 $\pi$ 的边界为一。由域截面拉回得到 $\widetilde x\in K_0(X_{R'})$。则
$$
                 \alpha|_{E'}-[\pi]\cdot\widetilde x|_{E'}
$$
来自某一 $\beta\in K_1(X_{R'})$。确实对延拓丛乘 $\pi$ 的两项锥就是它在闭纤维的限制，延拓虚类再取差即可。

取常族分解中恰一枚底微分。$[\pi]\cdot\widetilde x$ 的贡献为 $d\log\pi\otimes\gamma$，其中 $\gamma\in\Lambda$，由 [213 第一节](./213-dlog-field.md) 的常族零次结论。这里 $\widetilde x$ 自身带底域微分的部分在乘法后已经多于一枚，不会被本投影保留。另一方面 $\beta$ 的读数属于 $\Omega^1_{R'/L}\otimes_L U_L$。这由常族微分分裂、$X_0$ 上有限仿射覆盖与 $R'$ 平坦换底即得。$R'$ 在特征零下本质光滑，微分是有限自由的，且 $d\pi$ 模极大理想非零，由正则局部参数和余域的可分性可见。

所以
$$
     d\log\pi\otimes\left(\sum_i a_i b_i-\gamma\right)
                   +\sum_i d\log u_i\otimes b_i
$$
在 $R'$ 上正则。乘 $\pi$ 再模极大理想得括号严格为零，而非只在一个有理化的格商中为零。去掉第一项后，由微分嵌入分式域，整份正则等式已在 $R'$ 上成立。拉到 $\kappa$，由 $\beta|_\kappa$ 给出第二句，完成 (2)。

## 二　一条旗给出整行列式，全部旗给出次数整除

令
$$
        H=\{(a_i)\in\mathbb Z^r:\ \sum_i a_i b_i\in\Lambda\},
               \qquad \mathbb Z^r/H=G .
$$
从 $F'/F$ 出发，先任选一个延拓 $t_1=0$ 的离散赋值，分歧指数记 $e_1$。它的留数域有限于 $L(t_2,\ldots,t_r)$。在此留数域里任选延拓 $t_2=0$ 的赋值，继续到最后。每步的环都来自多项式坐标除子处离散赋值环的有限正规化再取局部化，符合 (2)。

以 $(f_i)=(t_i)$ 开始。每次把当前各 $f_i$ 的赋值写成一行，再把 $f_i$ 换成移去该次均匀化元幂后的首项 $\bar u_i$。由 (2)，每行落在 $H$，且确有下一次所需的整 $K_1$ 类。第 $j$ 步开始时，$i\ge j$ 的 $f_i$ 仍是对应的 $t_i$。所以取到一个下三角整矩阵，对角线为
$$
                              e_1,\ldots,e_r .
$$
各旗均给出满秩行格，指数为 $\prod e_i$。故 $G$ 必有限，且 $|G|$ 整除每条旗的这份乘积。

由[离散赋值的次数公式](https://stacks.math.columbia.edu/tag/0EXQ)，每一级的基域次数为 $\sum e f$，其中 $f$ 是本级留数域次数，正好也是下一级的起始域次数。最后留数域是 $L$，因其代数闭。因此
$$
                      [F':F]=\sum_{\text{全部旗}}\prod_i e_i .
$$
由逐旗整除得所求次数整除。若只沿单一参数作范数，通常只能得到群指数必须整除扩张次数，无法给出这个下界。

## 三　达到下界

若 $G$ 有限，按整格标准形取 $\mathbb Z^r$ 的基 $v_j$，使 $n_jv_j$ 组成 $H$ 的基，其中 $n_j>0$，$\prod n_j=|G|$。用 $V$ 表示各行是 $v_j$ 的幺模矩阵。写
$$
   b'_j=\sum_i V_{ji} b_i,\qquad
   s_j=\prod_i t_i^{(V^{-1})_{ij}} .
$$
于是 $F=L(s_1,\ldots,s_r)$，$\xi=\sum d\log s_j\otimes b'_j$。取 $w_j^{n_j}=s_j$。这些独立的单项式参数给出总次数恰 $\prod n_j$ 的扩张。可按次序开根，每次对新变量在零处用 Eisenstein。取满足 $P(\operatorname{ch}(x_j))=n_j b'_j$ 的 $x_j\in K_0(X_0)$，则
$$
                           \alpha=\sum_j [w_j]\cdot x_j
$$
为一份所求整类。这就证明 (1)。

例如取 $X_0=(\mathbf P^1)^r$，只投到余维一，$\Lambda$ 为各因子点类 $h_i$ 的整张成。令 $b_i=h_i/N$，$N>1$。每项都只需 $N$ 次，总费用却严格为 $N^r$。若全部换成同一 $h_1/N$，各项单独费用不变，而总费用恰降到 $N$，只开 $\prod_i t_i$ 的一个 $N$ 次根。两个例子的参数数、原簇、各自的分母和每一列独立的实现代价完全相同。差异来自这些方向在同一个整商中的关系。

## 四　与一般霍奇问题的关系

取 $L=\mathbb C$，则 $X_0$ 已可为任意光滑复射影簇，$P$ 可选单一余维。对一批贝蒂有理霍奇方向 $b_i$，其代数性同时成立等价于上面存在一份有限费用。证明中，任何一条旗都会返回 $X_0$ 上的一组真实零次类，系数矩阵在有理上可逆，因此恢复所有输入。从任意扩张见证返回时不必使用最小扩张。

若允许提前假设全部输入代数，就可取 $K_0(X_0)$ 的有理类清分母，构造第三节的最小费用见证。困难仍在于单凭贝蒂有理和霍奇型迫使有限费用。此页没有完成这一步。费用公式的内容是完整地解决常族上这些**已指定的对数形式**的同时实现次数，未要求所有一次类为分解类。
