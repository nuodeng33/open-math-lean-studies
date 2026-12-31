# 非约化完全交的独立复核 VIII　只给 $n$ 枚一次式时通常的二阶条件已经足够

这是 V 至 VII 容易直接应用的一种加强。与前几份一样是待独立审查的手证。全文 $m=n+1,\ n\ge2,\ d\ge3,\ s=m(d-2),\ q=s-d$。$I=\operatorname{Ann}L$，取 $n$ 枚线性无关的一次式 $x_i\in I_1$，$J=(x_i)$，$\Lambda=V_{\mathbb P}(J)\simeq\mathbb P^{n+1}$。不要求 $I$ 本身是完全交。

## 一　命题

假设
$$
    q\ge1,\qquad
    M(I_d I_d I_q)=0,\qquad s\ne 2d.
 \tag{1}
$$
则 $\lambda$ 在 $F|_\Lambda$ 的各不同不可约因子的原始类有理张成中。特别地，非零类迫使该限制多项式至少有两个不同因子。若原类的周期方程定义的芽光滑约化，通常的二阶条件已自动成立。$q=0$ 的三次四维簇没有用这个二阶检验。

当 $s=2d$，即 $(n,d)=(2,6),(3,4),(5,3)$，同一结论仍成立，除非下面三件事同时发生。

1. $\nabla F|_\Lambda$ 的线性张成恰为 $n+2$ 维，$F|_\Lambda$ 为光滑不可约多项式或其射影锥。
2. 在一组坐标中 $F=G(y')+\sum_{i=1}^r x_i^{\prime\prime} H_i(y',y^{\prime\prime})\bmod J^2$，$0\le r<n$，$y^{\prime\prime}$ 恰有 $r$ 个变量。
3. 在 $A=\mathbb C[y]/(\nabla G,H_1,\ldots,H_r)$ 上，有一枚 $\ell\in A_{d-2}$ 代表 $L$，使乘 $\ell:A_d\to A_{2d-2}$ 可逆。

不能由限制梯度达到最低维数就断言 $F|_\Lambda$ 光滑。常方向中可能有一部分在 $\Lambda$ 内，必须保留锥情形。

## 二　将通常检验升为 $M(J^2)=0$

取一般的 $b=N-n=m+1=n+2$ 个常梯度方向 $g_i$，$R=(J,g)$ 为 Artin 完全交理想。取 $A=S/R$，socle 次数
$$
                          t=(m+1)(d-2)=s+d-2 .
$$
$R\subset I$。若 $I$ 在某个 $k\le\max(d,q)$ 次比 $R$ 多出任一元素（当 $q\ge1$），则
$$
                       S_t=R_t+ I_k S_{t-k}.
$$
确实 $A_t$ 维数一，任何非零类在互补次数上有非零搭配。故对每个 $x_i x_j P$，$\deg P=t$，可把 $P$ 拆为含有 $I$ 中某枚次数不超过 $\max(d,q)$ 的因子的项。这也包括 $R_t$，因为 $R$ 的生成元次数只有 $1,d-1$。把该因子补到 $\max(d,q)$，再把两枚 $x$ 各补到剩余两份 $d,d,q$，逐单项式就得到 $M(x_i x_j P)=0$。此时 VII 的结论适用。

## 三　为什么对称临界次数以外必有额外元素

顶次配对给 $\ell\in A_{d-2}$ 使 $I/R=0:_A\ell$。令 $k=\max(d,q)$。若 $s\ne2d$，则 $k>s/2$，且 $k\le s$，从而
$$
        \dim A_k>\dim A_{s-k}
                    =\dim A_{k+d-2}.
$$
因此乘 $\ell$ 在 $k$ 次一定有核。这里用 $(1+\cdots+T^{d-2})^{m+1}$ 的系数从边缘到中间严格增加，正中若有相邻两项则相等。具体地，$s-k<k$ 且 $s-k<t-k$，所以较小指标严格更靠近边缘。严格增加可从两份乘积的三角系数起归纳。乘入下一份时，相邻差等于上一份在指标 $j$ 与 $j-(d-1)$ 的系数之差，在 $1\le j\le\lfloor t/2\rfloor$ 前者严格更靠近中心，负指标取零。

若 $s=2d$，$k=d$，两维相等。此时只须排除乘 $\ell$ 可逆。若可逆，$I_d=R_d$，低于 $d$ 的各次也相等，因为可把任一非零低次元素乘至非零 $d$ 次再用完美配对。于是所有 $\nabla F$ 的限制都在 $g$ 的张成中，维数恰为 $b$。这一维数由无基点性确保不能更小。

## 四　临界情形还剩怎样的二次项

令 $K=\{v:\partial_v F|_\Lambda=0\}$。上一步给 $\dim K=n$。记 $r=\dim(K\cap\widehat\Lambda)$，$\widehat\Lambda$ 表示仿射锥。按两子空间的相交关系选坐标，使 $K$ 由 $n-r$ 个 $x'$ 和 $r$ 个 $y^{\prime\prime}$ 方向张成，$\Lambda$ 由 $x'=x^{\prime\prime}=0$ 给出，$\# x^{\prime\prime}=r$。于是
$$
 F=G(y')+\sum_{i=1}^r x^{\prime\prime}_i H_i(y',y^{\prime\prime})\pmod{J^2}.
$$
$\nabla G$ 的 $b-r$ 枚与所有 $H_i$ 组成 $g$ 的一组基。$G$ 在 $b-r$ 个坐标的射影空间上光滑，否则一份非零奇点的直线锥乘任意 $y^{\prime\prime}$ 给射影 $r$ 维线性空间，$r$ 枚正次数 $H_i$ 不可能在其上无公共零点。若 $r<n$，则 $b-r\ge3$，此光滑多项式不可约。

取 $A_t$ 的同一个非零迹 $\tau$。由第二节只用 $R$ 生成元的部分，存在对称常数矩阵 $C=(c_{ij})$ 使
$$
      M(x_i x_jP)=c_{ij}\tau(P),\qquad L(P)=\tau(\ell P).
$$
对于 $v\in K$，写 $\partial_v F=\sum_i x_i B_{vi}$，其中 $B_{vi}$ 在模 $J$ 后唯一。$M(x_j\partial_v F P)=v(x_j)L(P)$，故
$$
                BC=\ell\, \big(v(x_j)\big)_{v,j}
                        \quad\text{在 }\mathbb C[y].
 \tag{2}
$$
因次数为 $d-2$，模去 $g$ 不产生任何关系。作为 $n$ 行的 $v$ 取 $K$ 的一组基。

$B$ 在 $\mathbb C[y]$ 的分式域可逆。这一步用原始类的有理性。按 $K$ 与补空间顺序写所有梯度，以 $(x,g)$ 为参数系，系数行列式为 $\det B$，允许一个非零常数。由正则列留数换元，$P_\lambda$ 在 Jacobian 环中为 $\ell\det B$ 的非零常数倍。若 $\det B=0\bmod J$，则 $P_\lambda\in I$，从而 $P_\lambda^2=0$，违背原始有理类自交非零。因此 (2) 给 $\operatorname{rk} C=n-r$。$r=n$ 时 $C=0$，VII 即已适用。其余情况确有 $M(J^2)\ne0$。

还可看出 $C$ 在上述坐标中仅有 $x'$ 的主块，且此块 $C'$ 可逆，$B$ 的 $x',x'$ 块为 $\ell(C')^{-1}$。因为右端的 $x^{\prime\prime}$ 列全零，所以 $C$ 的这些列也全零，再用其对称性即可。于是临界例外中，所有 $x'$ 方向的二次型都乘共同的 $d-2$ 次多项式。这是额外限制，尚未从它排除全部例外。
