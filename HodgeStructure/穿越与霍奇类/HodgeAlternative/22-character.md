# 在整张单点纤维上取迹

本篇把[第十九份](./19-binomial.md)的局部极限计算加强到有限秩的精确计算。先证明平面单点纤维上的一条已知表示论公式，以便固定符号和参数。设 $Z_n$ 是平面希尔伯特概形到对称积的 Hilbert–Chow 映射在 n 倍原点上的概形纤维。记 $\mathcal B$ 为秩 n 的重言丛，$\mathcal P$ 为等谱空间结构层的推前，带 $\mathfrak S_n$ 作用。对每个整数 l 及每个有 k 枚圈的置换 $\sigma$，有
$$
  \operatorname{Tr}\big(\sigma\mid R\Gamma(Z_n,\mathcal P\otimes
                   (\det\mathcal B)^{-l})\big)
             =(-1)^{n-k}\big(1+(1-l)n\big)^{k-1}.                   \tag{1}
$$
左边取各次上同调的交替和，包括 $l>0$ 的情形。

## 一　从 Macdonald 算子取普通特征标

用 [Haiman 定理 2.2、定理 3.18 与推论 3.19](https://math.berkeley.edu/~mhaiman/ftp/vanishing/van.pdf#page=22)。当 $l\le0$，取矩形分拆 $\nu=(-l)^n$，使对应的 Schur 函子为 $\det^{-l}$。则高次消失且总的双分次 Frobenius 级数为
$$
                        \Delta_{s_\nu}\nabla e_n=\nabla^{1-l} e_n .
$$
等号在总次数 n 上成立，因为矩形 Schur 多项式在 n 个变量上是它们乘积的 $-l$ 次幂。令 $m=1-l$。

为直接求普通特征标，先令 Macdonald 参数 $t=q^{-1}$。按[同文式 (72)](https://math.berkeley.edu/~mhaiman/ftp/vanishing/van.pdf#page=16)，
此时变换过的 Macdonald 基元是 $s_\lambda[X/(1-q)]$ 的非零倍数。确实，原 Macdonald 参数此时相等，内积即 Hall 内积，三角正交基为 Schur 基。这里使用幂和代入，$p_j[X/(1-q)]=p_j[X]/(1-q^j)$。$\nabla$ 的对应特征值为 $q^{n(\lambda')-n(\lambda)}$，其中 $n(\lambda)=\sum_i(i-1)\lambda_i$。

由对偶 Cauchy 恒等式，
$$
                 e_n[X]=\sum_{\lambda\vdash n}
                           s_{\lambda'}[1-q]\,s_\lambda[X/(1-q)] .
$$
只有钩形 $\lambda=(n-i,1^i)$ 不消失。这时
$$
          s_{\lambda'}[1-q]=(1-q)(-q)^{n-1-i},\qquad
               n(\lambda')-n(\lambda)=\binom n2-ni .
$$
第一式也可由 $h_0[1-q]=1,\ h_j[1-q]=1-q$（$j>0$）代入 Jacobi–Trudi 行列式看出。非钩形时首两行相同。

设圈长为 $j_1,\ldots,j_k$。令 $V_0$ 为去掉常数的置换表示。钩形的特征标为 $\chi_{\wedge^i V_0}$，由置换表示取外幂后用竖条规则及 $V_{\rm perm}=1\oplus V_0$ 即得。故 $\nabla^m e_n$ 在所给圈型的特征标为
$$
  \frac{(1-q)(-q)^{n-1}q^{m\binom n2}}{\prod_b(1-q^{j_b})}
       \det(1-q^{-1-mn}\sigma\mid V_0).
$$
置 $u=q^{-1-mn}$，行列式为 $\prod_b(1-u^{j_b})/(1-u)$。令 $q\to1$，得到 $(-1)^{n-1}(-1-mn)^{k-1}$，即 (1)。该极限是普通特征标，因为原式是有限维双分次表示的特征标。

对任意 l，先把 $\mathcal P$ 限制到 $Z_n$，按 $\sigma$ 的特征值取直和分项。张线丛幂后的 Euler 示性数对 l 是多项式，例如由射影空间中有限消解得到。故从全部 $l\le0$ 延拓到所有整数，证明 (1)。

## 二　移动支撑点

给任意 K3 曲面 S，取相对单点纤维
$$
        S\xleftarrow{a} W_n\xrightarrow{d}X_n=S^{[n]},\qquad
        W_n=S\times_{S^{(n)}}X_n ,
$$
其中第一侧由 $x\mapsto n x$ 给出。此处**不取解消**，使用整个概形纤维。由[Haiman 对零纤维的说明](https://math.berkeley.edu/~mhaiman/ftp/vanishing/van.pdf#page=10)及局部曲面坐标，它还是约化的。以下只需局部同构于曲面开集乘平面零纤维。

在 $X_n$ 上仍记两份丛为 $\mathcal B,\mathcal P$。则 $\det\mathcal B=\mathcal O(-\delta_n)$，见[Lehn 的边界类](https://arxiv.org/pdf/math/9803091#page=22)，因两者一陈相等且 Picard 群无连续部分及挠。设
$$
      V_\sigma(l)=
          \operatorname{Tr}_\sigma R a_* d^*
                     \big(\mathcal P\otimes\mathcal O(l\delta_n)\big)
$$
为先取特征值分项、再以特征值加权的曲面虚类。
其秩是 (1)，且
$$
                              c_1(V_\sigma(l))=0 .                  \tag{2}
$$

理由如下。平面局部坐标及平移给 $W_n$、两种丛限制和置换作用的局部乘积模型。因此每个直像上同调层都是局部自由的，逐点就是平面零纤维上的上同调。这一论证在 K3 的光滑局部变形族中照用，只要取相对局部坐标。等谱空间可以由互异点的有序图取约化闭包构造，局部模型也一样；每个置换的特征空间由常数幂等算子选出。

在任一小变形中，上述上同调丛的一陈随族平移，且在各纤维上为 $(1,1)$ 型。K3 的周期开集包含 Picard 群平凡的点，故每项一陈都为零。这证明 (2)。同样，$W_n$ 在曲面变形时局部为单点纤维与曲面坐标的积，作为 $S\times X_n$ 上的结构层给出平移的拓扑 K 类。可以在光滑总空间局部取有限自由消解；族的平坦性使导出纤维正好为普通结构层。
