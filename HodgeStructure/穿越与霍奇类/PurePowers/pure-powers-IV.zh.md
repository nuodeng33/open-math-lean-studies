# 任意维数下一张全对称覆盖能同时接收的全部纯幂读数

**手证，独立工作稿。** 本页与[响应矩阵](./pure-powers-V.zh.md)、[虚类、扭转和精确消去](./pure-powers-VI.zh.md)合成一套自足构造。前三页保留为每个目标各用一个新方向的另证。本次在同一批新方向中，同时使用全部可独立的纯幂。

## 1 结论

设 $X$ 为光滑连通复射影簇，$n=\dim X\ge1$，固定很丰沛类 $L$ 和正整数 $r$。对每个 $1\le p\le n$ 取
$$
               m_p=\binom{r+p-1}p .
$$
任意指定 $z_{p,i}\in{\rm CH}^p(X)_{\mathbb Q}$，$1\le i\le m_p$。允许零、任意符号及任意依赖关系。存在同一张有限平坦满射 $f:Y\to X$，$Y$ 光滑连通射影，及 $r$ 个除子类 $v_j$，使每一枚指定输入都是单个有理除子幂的推前
$$
    \boxed{\quad f_*D_{p,i}^p=z_{p,i},\qquad
                 D_{p,i}\in\mathbb Q f^*L+\sum_{j=1}^r\mathbb Q v_j .\quad}    \tag{1}
$$
写 $D_{p,i}=\sum_j d_{pij}v_j+t_{p,i}f^*L$。对每个 $p$，所有 $(\sum_j d_{pij}w_j)^p$ 在形式变量 $w_1,\ldots,w_r$ 中构成齐次 $p$ 次多项式的一组基。$n\ge3$ 时 $v_j$ 模旧除子是相对除子空间的一组基，Picard 数增量正好为 $r$，$\operatorname{Pic}^0$ 只差同源。特别，$r=1$ 允许每个余维各给一枚完全独立的 $z_p$，所得除子各只在同一方向上缩放和添加旧极化。

还可要求 $K_Y$ 丰沛，任意连通有限 étale 换底后仍连通，覆盖具有全对称单值。除子用有理系数，不要求数值有效。这里的覆盖次数不要求是某个完全幂。

## 2 一次读出对应的 Chow 系数

取
$$
 M=X\times\prod_{j=1}^r\mathbb P^{h_j},\qquad v_j=c_1(\mathcal O_j(1)),
 \qquad H=\sum h_j,\qquad h_j\ge n .
$$
给定有限批固定秩 $R_b\ge n$，每个是 $d_0=\operatorname{lcm}(1,\ldots,n)$ 的倍数，$\sum_b R_b=H$。选择顺序是先由第六页确定全部 $R_b$，再把它们的总和分为各个 $h_j$，空余秩可事先补足。

每个块 $b$ 有一枚系数全部严格正的有理线性式 $\ell_b$，多个块可用同一份。取正有理数 $\lambda_b$，充分大的正整数 $q,k$，$k$ 为 $d_0$ 次幂，记
$$
    w_j=\frac{k}{q}v_j,\qquad U_b=L+\ell_b(w).
$$
在 $X$ 上有秩 $R_b$ 的实际丛
$$
   [F_b]=R_b[\mathcal O_X(-a_bL)]+\beta_b,\qquad
             a_b=\eta q\lambda_b,\qquad \operatorname{rk}\beta_b=0,
$$
其中 $\eta>0$ 为一个很小的有理数。$\beta_b$ 允许随 $q$ 变化。[第六页](./pure-powers-VI.zh.md)给出选取和正性控制。令
$$
 \mathcal F=\bigoplus_b
 F_b\otimes\mathcal O_M\!\left((a_b+q\lambda_b)L+
                                   k\lambda_b\ell_b(v)\right).
$$
取一般截面零集 $Y$，记 $f$ 为到 $X$ 的投影。

按虚丛陈类扭转公式，将顶陈类写成
$$
 \begin{aligned}
    c_H(\mathcal F)&=q^H\left(\prod_b\lambda_b^{R_b}\right)\mathcal P,\\
    \mathcal P&=\prod_b
       \left[U_b^{R_b}\sum_{t=0}^n
           \frac{c_t(\beta_b)/(q\lambda_b)^t}{(U_b+\eta L)^t}\right].
 \end{aligned}                                                       \tag{2}
$$
展开 $(U_b+\eta L)^{-t}$ 时只保留 $L$ 的次数至 $n-t$。因 $R_b\ge n$，所有项已为多项式。具体地，在陈多项式上引入记账变量 $T$，写 $u=q\lambda_bU_b$。$t>0$ 一项在乘 $c_t(\beta_b)$ 前为
$$
 (1+uT)^{R_b}\frac{T^t}{(1+(u+a_bL)T)^t}
   =\sum_{\nu=0}^{n-t}(-1)^\nu\binom{t+\nu-1}\nu(a_bL)^\nu
             T^{t+\nu}(1+uT)^{R_b-t-\nu}
$$
模去乘 $c_t(\beta_b)$ 后必消失的项。取 $T^{R_b}$ 正得到上述展开。这里没有在 Chow 环中求任何逆。

对一枚有理线性式 $\ell'$ 和有理数 $x$ 定义 $D'=\ell'(w)-x f^*L$。将 $[w^h]$ 理解为取 $w_1^{h_1}\cdots w_r^{h_r}$ 的系数，有
$$
    f_* (D')^p
          =C\,[w^h](\ell'(w)-xL)^p\mathcal P,
             \qquad C=k^H\prod_b\lambda_b^{R_b}.                    \tag{3}
$$
这由正则截面公式与射影空间积分直接得到。$C$ 为正有理数的 $d_0$ 次幂。下面使每一份右端系数恰等于 $q^{-p}z_{p,i}$，于是只需
$$
           D_{p,i}=\frac{q}{C^{1/p}}
                   \left(\ell'_{p,i}(w)-x_{p,i}f^*L\right).
$$
注意 $\deg f$ 另含 $\prod_b\ell_b(w)^{R_b}$ 的多项式系数，通常不等于 $C$。

## 3 所有次数逐次解线性系统

取 $r-1$ 元非负整数组 $\gamma$，$|\gamma|\le n$。各组可调块均使用同一组号的线性式
$$
 \ell_\gamma(w)=\ell(w)+\epsilon\sum_{j<r}\gamma_jw_j,\qquad
                       \ell(w)=w_1+\cdots+w_r.
$$
[下一页](./pure-powers-V.zh.md)证明可选同一份正有理 $\epsilon$，使对每个 $p$，所有 $|\gamma|\le p$ 的 $m_p$ 个组号，对任何一组构成 $p$ 次基的 $(\ell'_{p,i})^p$，响应表
$$
       M^{(p)}_{i,\gamma}=[w^h]\,
          \ell'_{p,i}(w)^p\frac{\prod_b\ell_b(w)^{R_b}}{\ell_\gamma(w)^p}
                                                                         \tag{4}
$$
均可逆。每组至少有一枚秩不小于 $n$ 的块，故右边是多项式。若某块的 $\beta_b$ 第一份可能非零陈类为 $c_p$，它不改余维小于 $p$ 的任何读数。在余维 $p$ 时只新增 (4) 对应列乘 $c_p(\beta_b)/(q\lambda_b)^p$，因为 $c_p$ 已占满源自 $X$ 的余维。该列与 $x_{p,i}$ 无关。

先取各 $\ell'_{p,i}$ 接近 $\ell$，再把 $x_{p,i}$ 选得使 $\beta_b=0$ 时的标量项任意接近零。然后按余维递增，把所需差的各个系数用 (4) 解开，逐组用陈类作出。由于前几层会在后面产生额外项，必须预留足够多的实际丛，且不能让这些项破坏正性。详见[第六页](./pure-powers-VI.zh.md)。

## 4 精确像及最优增量

若 $n\ge3$，在有理 Chow、Betti 代数像或数值环内，记 $D_X$ 为一次部分。则本构造还保证
$$
 f_*\mathbb Q[D_Y]=\mathbb Q[D_X]\cdot
                     \langle 1,\ z_{p,i}\text{ 全部}\rangle_{\mathbb Q}.
$$
右侧包含于左侧由 (1) 和投影公式。为证另一侧，对次数归纳。每个纯新单项式按各 $\ell'_{p,i}$ 的 $p$ 次基展开；把 $\ell'_{p,i}$ 换回 $D_{p,i}$ 后，差项至少含一份旧除子，故可用低次归纳。其余任意除子都由旧除子和这 $r$ 个辅助方向张成。

因此当清单在某个次数的输入给出模旧除子后线性独立的 $m_p$ 枚方向时，$r$ 也是可能的最小值。因为少一份新方向，普通 $p$ 次单项式已经放不下这些独立方向，更不可能用纯幂实现。对任意给定含一的分次 $\mathbb Q[D_X]$ 子模，只要各次所需的新生成元数不超过 $m_p$，就能把任意指定的这批生成元逐个由**单个**纯幂实现，且推前像仍恰为该子模。这里的“模旧除子”指模去该子模的上一层与 $D_X$ 的乘积。未给定任何循环代表的有理霍奇类仍不在构造输入之列。
