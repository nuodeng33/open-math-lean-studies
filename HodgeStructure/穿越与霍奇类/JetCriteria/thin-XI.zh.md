# 稀薄余维独审（十一）在全部奇方向共同的核上，内区比例为一个外代数分式

本页用 [七](./thin-VII.zh.md)、[九](./thin-IX.zh.md) 的奇分支，假定不存在第九页的共同实权且 $B(X)$ 失败。与动机分支 jets 381–382 和正规函数分支 306–307 相同，设
\[
 W=\bigoplus_{\ell>0,\ \ell\ {\rm odd}} W_\ell
\]
为无穷小保持 $Q$、逐槽带号作用杀掉所有实际代数张量的**全体**奇算子。位移齐次分解不破坏条件。第七页末的论证适用于任一奇算子及两枚齐次奇算子的反交换子，故所有非零位移为正，所有算子两两反交换。记
\[
      m_\ell=\dim W_\ell,\quad m=\sum m_\ell,\quad
                     \delta=\sum\ell m_\ell .
\]
$W_\ell$ 由有理方程给出，仍受 $H$ 保持。相对于霍奇圆，奇位移只有奇权，故每一非零 $m_\ell$ 为正偶数，$m\ge2$。行列式为平凡表示。确实作用在实结构下受 $C$ 交换的复共轭保持，迹为实，$H$ 连通，故行列式恒一。也可用有理霍奇结构的最高外幂。

令 $K_n$ 为 $V^{\otimes n}$ 中所有这些算子的带号逐槽和的共同核，$J_n$ 为按一组基取全积的像。记 $(K_n)_{2p}^H$ 为其 $2p$ 次上的霍奇群不变量。同 [十](./thin-X.zh.md)，令 $2p/n\in[\epsilon,2d-\epsilon]$，$tF'(t)/F(t)=2p/n$。本页证明
\[
 \boxed{\quad
 \frac{a_{n,p}}{h_{n,p}}\le
 \frac{\dim (K_n)_{2p}^H}{h_{n,p}}
   =\frac{t^\delta}{\prod_\ell(1+t^\ell)^{m_\ell}}
               +O_{X,\epsilon}(n^{-1/2}) .\quad}                    \tag{1}
\]
而且 $b_{n,p}/h_{n,p}\ll_{X,\epsilon}\exp(-c_\epsilon n)$。在总余维相加时，及任何距中间余维为 $o(n)$ 的单一余维，右端均趋于 $2^{-m}\le 1/4$。这给出共同核本身的等价量，非只余一项位移的上界。没有断言代数类占满共同核。

## 一、具有霍奇群作用的自由块

令 $\Lambda=\bigwedge W$，取各生成元原来的正奇次数。由反交换，每个张量幂都是左 $\Lambda$ 模，且与 $H$ 的作用相容。$T=V^{\otimes m}$ 上存在非零的双重分解
\[
             T=P\oplus N,\qquad P\simeq\Lambda\otimes B ,
\]
分次、$H$ 及 $\Lambda$ 作用都保持，此处 $\Lambda$ 只在右边第一因子上左乘。只要求 $P\ne0$。

选 $m$ 对齐次向量和齐次泛函 $v_i\in V_{j_i}$、$\varphi_i\in V_{j_i+\ell_i}^\vee$，使 $D\mapsto\varphi_i(Dv_i)$ 组成 $W^\vee$ 的基。这些读数张满对偶，因为 $W$ 是具体矩阵空间。若 $D_1,\ldots,D_m$ 为齐次基，写 $b=D_1\cdots D_m\in\Lambda$。则
\[
   (\otimes_i\varphi_i)\big(b(\otimes_i v_i)\big)
           =\pm\det\big(\varphi_i(D_jv_i)\big)\ne0 .
\]
确实每个输出测试均要求改变本槽次数，故 $m$ 枚算子每槽恰好一枚。按槽重排全是奇交换，按槽就位后对原输入的符号只依各 $j_i$ 和槽序。这一论证容许所有有效输入次数不同。

在 $T$ 上选 $\ker b$ 的分次 $H$ 稳定补空间 $B$。作用给出的 $\Lambda\otimes B\to T$ 单射，因为任何非零核向量取长度最短的非零系数，乘上其补字后得到非零的 $b$ 项，与 $b|_B$ 单射矛盾。其像即 $P$。取顶次系数给 $\Lambda$ 上完美乘法配对，故 $\Lambda$ 自内射。具体地，$\Lambda$ 同构于正则右模的线性对偶，而到后者的模映射等同源上的任意线性泛函，故可沿子模延展。由此从 $T$ 到 $P$ 有模收缩。先取收缩的零位移分量，再按 $H$ 平均，仍为收缩及模映射。取核即 $N$。

对任意相容模 $Y$，$P\otimes Y$ 仍是自由的。取生成空间 $B\otimes Y$，逐槽作用给出 $\Lambda\otimes(B\otimes Y)\to P\otimes Y$。按进入 $P$ 内自由因子的外幂长度过滤，矩阵三角，所有生成元全进入第一槽给对角恒等。故仍为分次且 $H$ 等变同构。其上 $K=J$ 就是最高外幂乘生成空间。

## 二、按首次遇到自由块展开

以 $\chi_U=\operatorname{tr}(g(tz)^J|U)$ 记分次迹，$J$ 在此式只指次数。令 $n=mq+r$，$0\le r<m$，
\[
 f=\chi_V,\quad e=\chi_\Lambda,\quad n_0=\chi_N,\quad b_0=\chi_B,
                       \qquad R=N^{\otimes q}\otimes V^{\otimes r}.
\]
由首个自由块所在位置及上节的自由性（换块用分次置换），有
\[
 \begin{aligned}
   f^m&=e b_0+n_0,\\
   \chi_{K_n}&=(tz)^\delta b_0
         \sum_{a=0}^{q-1}n_0^a f^{n-m(a+1)}+\chi_{K(R)},\\
   e\chi_{K_n}&=(tz)^\delta(f^n-\chi_R)+e\chi_{K(R)}.                 \tag{2}
 \end{aligned}
\]
第二式中最高外幂的迹就是 $(tz)^\delta$，因行列式平凡。$K_n/J_n$ 只来自 $R$。

$t$ 在指定正紧区间，$P\ne0$ 保证存在统一 $\rho<1$ 使 $|n_0|\le\rho F(t)^m$，故 $\chi_R,\chi_{K(R)}$ 一律为 $O(\rho^q F(t)^n)$。第八页配对论证给 $b_{n,p}\le\dim(K_n/J_n)^H_{2p}$，因为 $J_n$ 包含于任一基生成元的像中，遂由第十页 (3) 得指数界。

## 三、只在主峰邻域作除法

用第十页 (3) 在 $u=0$ 的结论，所需的全部输入仅涉及 $H$ 和 $V$，不涉及实权。在 $g z^J=1$ 处，诱导在 $W$ 上的 $g z^J$ 也恒等，因为 $W$ 是 $V$ 的算子空间的子模。故
\[
                 e=\prod_\ell(1+t^\ell)^{m_\ell},
                 \qquad z^\delta=1 .
\]
峰附近可由 (2) 第三行除以 $e$，得
\[
   \chi_{K_n}
       =\frac{(tz)^\delta}{e} f^n+O(\rho^qF(t)^n).
\]
前置光滑函数与其在峰上的值之差至多是距峰的常数倍。按第十页的高斯上界，在这些固定邻域积分后，相对于 $t^{2p} h_{n,p}$ 的误差是 $O(n^{-1/2})$。

峰外不能假定 $e\ne0$。此处改用 (2) 第二行，不作除法。因 $|f|/F(t)\le\rho'<1$，每项的相对上界为 $C\rho^a(\rho')^{n-m(a+1)}$，总和仍指数小。积分取 $z^{2p}$ 系数，再除以霍奇维数便得 (1)。全部余维相加时取 $t=z=1$、只积 $H$；主册 926 的单位峰估计及同一证明仍成立。
