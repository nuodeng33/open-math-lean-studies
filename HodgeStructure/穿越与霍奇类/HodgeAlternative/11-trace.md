# 从有序点读出球面丛的整首项

本篇只在一张初始 K3 曲面 S 上计算。取球面向量丛 V，秩 $r=p^a$，$p>n\ge2$ 为奇素数。记 $X_n=S^{[n]}$，$I_n\subset X_n\times S^n$ 为有序点的等谱希尔伯特概形。用 $\mu$ 表示曲面二次类的自然提升，$\delta$ 表示半例外除子。令
$$
                   E=(\operatorname{pr}_{X_n*}
                   (\mathcal O_{I_n}\otimes V^{\boxtimes n}))^{\mathfrak S_n}.
$$
这是 [O’Grady 定义 3.1、命题 3.2](https://arxiv.org/pdf/2211.08970#page=8) 的正号丛。置
$$
             M=\operatorname{ch}(E)\exp\big(-\mu(c_1(V))/r\big).
$$

用下标 i 表示上同调次数 $2i$。记 $q_j(\gamma)$ 为加一枚长度 j 的重点、附曲面类 $\gamma$ 的 Nakajima 创生算子。外部变量的权为 j，真空权零。记 $\mathbf p$ 为曲面点类，$1$ 为曲面单位类。下式中的指数是自由交换创生算子作用于真空的指数，非希尔伯特概形上的杯积指数。

**首项公式。** 当 $0\le i\le n$ 时，$r^{i-n} M_i$ 在 p 处整，且
$$
       r^{i-n} M_i\equiv
        \left[\exp\!\left(\sum_{j\ge1}
                    \frac{q_j(1)}{j^2}+q_j(\mathbf p)\right)
                  |0\rangle\right]_{\mathrm{wt}=n,\ i}
                                      \pmod p .                     \tag{1}
$$
括号内的和约定整组 $\frac{q_j(1)}{j^2}+q_j(\mathbf p)$ 对 j 求和。

## 一　在光滑环境取有限群的迹

取 $\sigma\in\mathfrak S_n$，圈长为 $j_1,\ldots,j_l$。在光滑射影簇 $X_n\times S^n$ 上取固定点嵌入
$$
                 i_\sigma:X_n\times S^l\hookrightarrow X_n\times S^n .
$$
以 $N_\sigma$ 记其法丛，$\operatorname{tr}_\sigma$ 在等变 K 类上表示先在固定簇按特征值分解，再取带这些特征值的和。设
$$
       K_\sigma=
          \frac{\operatorname{tr}_\sigma
                           (L i_\sigma^\ast\mathcal O_{I_n})}
               {\operatorname{tr}_\sigma
                           (\lambda_{-1}N_\sigma^\vee)}
                \quad\in K^0(X_n\times S^l)
                         \otimes\mathbb Z_{(p)}[\zeta] .             \tag{2}
$$
这里 $\zeta$ 的阶可取 $\sigma$ 的阶，$K^0$ 可用代数 K 群。分母的秩为 $\prod j_t^2$，因为每个非平凡的圈特征值在法方向有两份。因此分母在所列系数上可逆。可将特征值加权类视为带系数的虚丛，用秩零理想的幂零性取逆。该幂零性也可由支撑维数过滤看出，乘秩零类在每个不可约支撑的泛点均为零，故严格降维。

等变固定点公式在这里给出
$$
   \operatorname{tr}_\sigma\operatorname{pr}_{X_n!}
          (\mathcal O_{I_n}\otimes V^{\boxtimes n})
               =\operatorname{pr}_{X_n!}
                  \left(K_\sigma\prod_{t=1}^l\psi^{j_t}V_t\right).
                                                                    \tag{3}
$$

说明本处的公式。只看 $\sigma$ 生成的循环群，取表示环在生成元的特征值分量。在固定簇之外按稳定子分层。每一层的稳定子 H 为真子群，取一枚在 H 上平凡、在生成元处不等于一的字符。该字符给出的平凡线丛带权后，因商群自由作用而从几何商拉回。在等变凝聚 K 群中，它与一之差为幂零算子。确实，可在商上按支撑维数递降，每个泛点上这枚普通线丛可平凡化。另一方面在指定特征值分量上该差是非零数。因此每一层在此分量上消失。由等变凝聚 K 群的局部化正合列，固定簇推前满射。再用正则嵌入自交公式，逆正是导出拉回后除以 $\lambda_{-1}N_\sigma^\vee$。这就给出 (3)，其中圈在等同各份 V 后作用于外积的迹是 Adams 运算，由分裂原理即得。此论证可先扩系数到分圆数域，所需的 p 处整性由 (2) 单独保证。

特别注意，取导出拉回的是嵌在**光滑乘积**中的结构层。没有对奇异的 $I_n$ 自身使用光滑固定点公式。

## 二　支撑维数和逐圈的一个因子

在 $X_n\times S^l$ 中，式 (2) 的支撑满足
$$
                \operatorname{hc}(\xi)=\sum_{t=1}^l j_t x_t ,
$$
其中 hc 是 Hilbert–Chow 映射。先令 $x_t$ 两两不同。由[曲线型重点稠密及单点 Hilbert 纤维维数定理](https://homepages.math.uic.edu/~coskun/gokova.pdf#page=7)，支撑在此处的维数是
$$
                  2l+\sum_t (j_t-1)=n+l.
$$

若只剩 $l'<l$ 个不同的支撑点，维数至多 $n+l'$，故这些位置不影响顶维循环。在若干指定下标 $t\in J$ 先放曲面点类时，取指定点两两不同。维数上界一律减掉 $2|J|$，故同样的严格比较仍然成立。

核对顶维重数。在长度为 j 的一枚曲线型重点附近，取曲面局部坐标 $x,y$ 使该子概形由
$$
                      P(x)=0,\quad y=Q(x)
$$
给出，其中 P 为 j 次首一多项式，$\deg Q<j$。有序图在这个图表上以 P 的有序根 $x_1,\ldots,x_j$ 和 Q 的系数为坐标，$y_i=Q(x_i)$。这给的是约化等谱空间本身，因为坐标等式定义光滑簇，且互异根在其中稠密。

限制到一个 j 圈的固定簇时，在等谱空间上取两组差分方程，分别要求 $x_i$ 全相等及 $y_i$ 全相等。前者为 $j-1$ 条正则方程，后者由前者推出。多余的 Koszul 部分在共同零点上的表示就是一份去掉常数的 j 维置换表示。更具体地，平均去常数后，差分向量 $\bar y$ 可以写成某个矩阵乘 $\bar x$，再平均矩阵可取等变表达。故可把第二组生成元等变地消成零。取交替迹贡献
$$
                          \prod_{\lambda^j=1,\ \lambda\ne1}(1-\lambda)
                                      =j .
$$
与 (2) 分母中的 $j^2$ 相除，顶维重数每一圈为 $1/j$。指定点条件在此一般位置仅固定一份 $(x,y)$，与共同零点簇横截。

## 三　读出 p 处的最低次

在上述支撑上，$\mu(c_1(V))=\sum j_t c_1(V)_t$，因为两边的线丛都由同一对称积上的线丛拉回。因此 (3) 中计算 M 时，可以把指数移入各圈。这一步在有理上同调中成立。例如先把支撑上的 K 类写成凝聚层的和，用具有支撑的投影公式即可。球面条件给 Mukai 平方 $-2$，从而
$$
       \operatorname{ch}(\psi^j V)\exp(-j c_1(V)/r)
                    =r+j^2(1/r-r)\mathbf p .
$$

对每个 $J\subseteq\{1,\ldots,l\}$，令 $B_{\sigma,J}$ 为 (2) 乘上指定位置的点结构层再向 $X_n$ 作 K 推前。由前两节及 $X_n$ 光滑性，$B_{\sigma,J}$ 为 p 处整 K 类，允许添入 $\zeta$。它有余维至少
$$
                        d=n-l+2|J|
$$
的支撑。其第 d 项陈特征为顶维带重数基本类，即
$$
             \operatorname{ch}_d B_{\sigma,J}
                =\left(\prod_t j_t^{-1}\right)
                       \left(\prod_t q_{j_t}(\gamma_t)\right)|0\rangle,
                   \quad
                 \gamma_t=\begin{cases}
                   \mathbf p &t\in J,\\
                   1 &t\notin J .
                 \end{cases}                                      \tag{4}
$$

在把这份有序关联类写成创生算子的乘积时，点互异处加入各重点的旗唯一。任何额外碰撞项的投影落在第二节的较小维数集，故不出现在基本类中。一般位置的交也可由不交小邻域中希尔伯特概形的乘积分解核对。式 (4) 采用整顺序的创生算子，不把相同长度的圈预先除以阶乘。

按第三节的逐圈等式，M 为以下各项对 J 求和、对 $\sigma$ 平均：
$$
               r^{l-2|J|}(1-r^2)^{|J|}
                   \left(\prod_{t\in J}j_t^2\right)
                         \operatorname{ch} B_{\sigma,J}.
$$
第 i 次乘以 $r^{i-n}$ 后，$i<d$ 时由支撑消失，$i>d$ 时有 $r^{i-d}$ 因子。由于 $i\le n<p$，普通 K 类的 $\operatorname{ch}_i$ 在 p 处整。故模 p 后只剩 $i=d$。这里把 p 处整性放在了**推前后的 K 类**上，没有假定固定点环境中的高阶陈特征都在 p 处整。

每个圈型在平均中另有系数 $\prod_j 1/(j^{m_j}m_j!)$，其中 $m_j$ 是长度 j 的圈数。与 (4) 合并，单位标记的每圈给 $1/j^2$，点标记的每圈给一。最后按重数除以阶乘便是 (1)。等式两端均为有理类，右侧分母只含不超过 n 的素数，分圆扩域中的模 p 等式可以降回 $\mathbb Z_{(p)}$。涉及整上同调无挠性也可参照上引 O’Grady 的 Remark 3.3。
