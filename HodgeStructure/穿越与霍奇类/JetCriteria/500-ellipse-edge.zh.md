# 500　谱秩下界达到等号时只剩最高陈类的一次指定幂

接 [499 第二节](./499-ellipse-order.zh.md)，沿 $d$ 枚根有序化取谱秩 $q>0$ 的自由表。$m=r-1>0$。记 $R$ 为有序盖的偶数次有理上同调，$V$ 为奇数次部分，是 $R$ 模。记 $\varepsilon:R\to H^0$ 为次数零投影，$\mathfrak a$ 为所有**常数项为零且置换不变**的偶类生成的理想。用 $\Theta:V\to P$ 表示先在 $S_d$ 上平均、经底拉回逆下降、取第 $N$ 次再投影到 $P$。则
$$
           \Theta(\mathfrak a V)=0,                                         \tag{1}
$$
因为每枚理想生成元可先下降，剩余的奇类平均后也是正次。这里不要求有序盖连通，不以某一分量取值代替完整 $H^0$。

令
$$
       C_i(t)=\sum_{j=1}^q c_j(W_i)t^j,\qquad
       L_i=x_i^*\lambda,\qquad
       b_k=\frac{(-1)^{m-1}}{(m-1)!}\frac{(-1)^{k-1}}{k}\quad (k\ge1),
       \qquad b_0=0 .
$$
由总陈类取对数的恒等式，
$$
                   \operatorname{ch}_m(W_i)
                           =\sum_{k=0}^m b_k[t^m] C_i(t)^k .
$$

在 $R[t][T]$ 中，$\prod_{i=1}^d(T-C_i(t))-T^d$ 的每一枚系数都在 $\mathfrak a$ 内。确实置换只换根的次序，且取 $\varepsilon$ 后 $C_i$ 全零。在 $(R/\mathfrak a)[t]$ 代入 $T=C_i(t)$，得每个 $C_i(t)^d=0$。若 $m>(d-1)q$，$k<d$ 又有次数不足，故由 (1) 与 499 的正合滤过，
$$
                           \pi\chi_N(X)=0.
$$
而当 $m=(d-1)q$ 时，模去 $\mathfrak a$ 只有 $k=d-1$ 能留下，且该系数就是最高陈类的幂。因此
$$
       \boxed{\quad
          \pi\chi_N(X)=
             \pm b_{d-1}\,\Theta\left(\sum_{i=1}^d
                                  c_q(W_i)^{\,d-1} L_i\right).\quad}        \tag{2}
$$
这里 $d\ge2$。特别地，三根表若 $r-1=2q$ 且要在下界上取得非零读数，就必须在这份**同一根的最高陈类平方**上读到非零。公式不保证一定存在这样的表。

[OrbitRankProof](./OrbitRankProof/OrbitRankTop.lean) 中的 Lean 核心是这个二变量消项。它允许任意交换环、任意置换族、任意截断系数 $b_k$ 和任意在所述乘积上取零的加法映射。上同调输入、紧支撑或有序化后的特征丛、正合列与奇次陈特征粘合仍是手证。
