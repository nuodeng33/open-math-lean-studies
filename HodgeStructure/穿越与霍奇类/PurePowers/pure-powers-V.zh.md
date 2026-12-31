# 一份截断的硬 Lefschetz 配对保证全部纯幂彼此独立

沿用[第四页](./pure-powers-IV.zh.md)的记号。本页只在射影空间乘积上计算。记
$$
    W=\mathbb Q[w_1,\ldots,w_r]/(w_1^{h_1+1},\ldots,w_r^{h_r+1}),
   \quad H=\sum h_j,\quad \ell=\sum w_j .
$$
要求 $h_j\ge n$ 且 $H\ge 2n$。这些在选各组的总秩时预先满足。$W$ 是辅助射影乘积的有理 Chow 环，也等于偶上同调按半次数重排。沿用 $[w^h]$ 的顶次积分记号。

## 1 先证明列向量张满所有互补次数

令
$$
   P_\epsilon(w)=\prod_b\ell_b(w)^{R_b},\qquad
   C_\gamma(\epsilon)=P_\epsilon(w)/\ell_\gamma(w)^p,
   \qquad \ell_\gamma=\ell+\epsilon\sum_{j<r}\gamma_jw_j .
$$
取全部 $|\gamma|\le p$，先在多项式环里消除分母，才取 $W^{H-p}$ 的像。设 $\alpha\in\mathbb N^{r-1},\ t=|\alpha|\le p$。用前向差分改换列
$$
      \widehat C_\alpha(\epsilon)=
        \sum_{0\le\gamma\le\alpha}(-1)^{|\alpha-\gamma|}
              \binom\alpha\gamma C_\gamma(\epsilon).
$$
多重二项式逐位置相乘，按总次数排列，换列矩阵下三角且对角为一。则
$$
 \lim_{\epsilon\to0}\epsilon^{-t}\widehat C_\alpha(\epsilon)
       =(-1)^t p(p+1)\cdots(p+t-1)\,
                           w^\alpha\ell^{H-p-t}.                   \tag{1}
$$
确实，先在有理函数域 $\mathbb Q(w_1,\ldots,w_r)$ 内把共同因子 $P_\epsilon$ 提出，对各分母在 $\epsilon=0$ 展开。一个多项式在某一 $\gamma_j$ 的次数低于 $\alpha_j$ 时相应差分为零。恰到 $t$ 次时只留 $\gamma^\alpha$ 这一项，差分系数为 $\prod\alpha_j!$，与多项式展开中的阶乘合并给出上式。$P_0=\ell^H$。因原始每列都是多项式，此处得到的是逐系数极限，随后才在截断环中比较。

$\ell,w_1,\ldots,w_{r-1}$ 为一组坐标，所以所有
$$
                           w^\alpha\ell^{p-t}
$$
给出 $W^p$ 的一组基，因为 $h_j\ge n\ge p$。乘 $\ell^{H-2p}$ 为同构 $W^p\to W^{H-p}$，这是辅助射影乘积上的硬 Lefschetz。也可以给每个 $w_j$ 的幂串配上降算子
$$
        w_j^a\longmapsto a(h_j-a+1)w_j^{a-1};
$$
各串张量积的升算子是乘 $\ell$，由有限维 $\mathfrak{sl}_2$ 分解直接验证同构。故 (1) 的极限列是一组基。充分小的正 $\epsilon$ 使原列也成基，所有 $1\le p\le n$ 可同时选取。$r=1$ 时仅有空多重指标，一份列已经非零。

## 2 行也可以全部取成纯幂

在 $\ell$ 的任意小有理邻域内，可取 $m_p$ 枚有理线性式 $\ell'_{p,i}$ 使其 $p$ 次幂独立。具体取
$$
              \ell'_{p,i}=\ell+\epsilon\sum_{j<r}\alpha_j w_j
                   \qquad(|\alpha|\le p).
$$
与上面相同，按各位置取前向差分并除以 $\epsilon^t$，极限是
$$
                p(p-1)\cdots(p-t+1) w^\alpha\ell^{p-t}.
$$
故这些行构成 $W^p$ 的一组基。取正有理的充分小 $\epsilon$，行列同时满足要求。$W^p$ 与 $W^{H-p}$ 的顶次配对非退化，由互补单项式即可核对。因此[响应表 (4)](./pure-powers-IV.zh.md)对每个 $p$ 均可逆。

## 3 少量有理改动即可让所有背景任意小

把所有可调虚丛先置零。对第 $p,i$ 行，待消的纯 $L^p$ 系数是
$$
       f_{p,i}(x)=[w^h]\,(\ell'_{p,i}(w)-x)^p
                                  \prod_b(1+\ell_b(w))^{R_b}.
$$
在 $\epsilon=0$ 处，它等于
$$
    \frac{H!}{\prod_j h_j!}\sum_{j=0}^p\binom pj\binom Hj(-x)^{p-j}.
$$
由 Rolle 定理，这个多项式有 $p$ 个不同正根。为直接验证，计算
$$
 \frac1{p!}\frac{d^p}{dt^p}\big[t^H(t-1)^p\big]
     =t^{H-p}\sum_{j=0}^p\binom pj\binom Hj t^{p-j}(t-1)^j .
$$
逐次应用 Rolle 得末次在 $(0,1)$ 有至少 $p$ 个不同根，令 $x=t/(1-t)$ 即给出所需正单根。于是选定的 $\epsilon$ 充分小时，所有 $f_{p,i}$ 各有正单实根。先固定这同一个有理 $\epsilon$，从而全部响应矩阵已固定且可逆。之后将每个 $x_{p,i}$ 取为其相应正实根附近的有理数，就能使全部纯标量任意小。

此处不要求根自身有理。最终消去是[第六页](./pure-powers-VI.zh.md)的有限个有理等式。行列式尽管可能很小，先固定它们再将标量余量取小即可。
