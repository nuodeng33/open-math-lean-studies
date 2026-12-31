# 在投影次数与选择分支数之间有精确的乘法整除

沿第 68 页，$X$ 光滑复射影 $\dim X=2n$，$H$ 很丰沛，$d$ 为正整数。以下手证只要求方程可在每点独立取值。记
$$
     A=H^0(X,H^d)^{n+1},\quad S=\mathbb P^n,\quad
        \mathscr I\subset A\times X\times S
$$
为第 68 页完整关联。取一份整的有理参数族，即在 $A$ 的非空开部上有次数 $e$ 的有限 étale 覆盖 $T$，在其每份分支有一枚 $f$ 的多截面，向 $S$ 泛有限支配，次数 $k>0$。允许与基轴例外相交，乃至整枚多截面都支撑在例外中。可要求 $T$ 连通，且相关循环均平坦，向 $X$ 的推前有同一 Betti 类 $\lambda$。记 $l=\int_X h^n\lambda$，允许 $l=0$。

则
$$
             d^n\mid ek,\qquad
             d^{n+1}\mid e(d^n l-k).                               \tag{1}
$$
特别对任何只在非空参数开部上代数选取、且 $e$ 与 $d$ 互素的多截面， $k$ 必为 $d^n$ 的正倍数，且 $k/d^n\equiv l\bmod d$。若完全落在例外中，$ek$ 必为 $d^{n+1}$ 的正倍数。这是对**整批分支**的结论，不能把 $e$ 无条件删去。

## 1　直接在整 Chow 群计算

在参数开部取 $T$ 的迹循环，再在 $\mathscr I$ 中闭合，不除以 $e$。因 $\mathscr I\to X\times S$ 是向量丛，整 Chow 同伦不变性与射影丛公式给出一份表达
$$
                     \sum_{j=0}^n\gamma_{n-j}\eta^j ,
             \qquad \gamma_j\in{\rm CH}^j(X),\quad
                          \eta=c_1(\mathcal O_S(1)).
$$
这里关联内的相对循环余维为 $n$。在一般 $a$ 限制，再向 $X\times S$ 推前，所得类是这份表达乘
$\sum_{i=0}^n(dh)^{n-i}\eta^i$，因完整关联是 $H^d\boxtimes\mathcal Q$ 的正则零集。与 $\eta^n$ 相交取次数，再单独向 $X$ 推，分别给
$$
       ek=d^n\int_X h^n\gamma_n,\qquad
       e\lambda=\operatorname{cl}\!\left(
                    \sum_{j=0}^n d^j h^j\gamma_{n-j}\right).
$$
两式相消即得 (1)。同时对每份本原 $\alpha$，
$$
                   \int_X\alpha\gamma_n=e\int_X\alpha\lambda.
$$
$\gamma_n$ 没有被证明有效，不能将 $ek/d^n$ 直接当成一枚已知有效代表的次数。

## 2　哪些量是实际可达的

固定 $X$ 上一枚 $n$ 维整子簇 $Z$，取其严格变换。一般投影的基轴避开 $Z$，限制为有限态射，故 $e=1$、$k=d^n\deg_H Z$，取到 (1) 中的整倍率。若取 $X=\mathbb P^{2n}$、$H=\mathcal O(1)$ 和线性 $Z$，便有 $k=d^n$。例外一侧则可先固定一个 $n+1$ 维子簇 $Z'$，将 $\Gamma\cap Z'$ 的各个点作常值截面。一般时所取点共 $d^{n+1}\deg_H Z'$ 枚，见证族按参数分支计，$k=1$，$l=0$。线性情形整个批次正好 $d^{n+1}$，参数连通性也可由指定一枚基点的向量丛关联看出。

对很一般 $a$ 上未预先指定的一枚实际循环，Hilbert 铺开和一般切片仍能产生某项有限的 $e$，保持其次数与 Betti 类。这个 $e$ 缺少先验上界。低 $k$ 所节约的代价可能转移到代数选择的分支数。在第 69 页欲实现原簇有理霍奇方向时，这层整除并不自动提供非零配对。
