# U36：任意块行数的加列上界与 Perron 方向的精确增量

**范围。** 有限维相容复矩形块，$2\le p\le4$。基表不要求已满足范数比较，允许奇异、新列部分为零。证明为经典推导，未 Lean，不主张首创。下文的任意块行数只指**单步增量**；不是任意行数的上界猜想。

## 1. 结论

设 $W=(W_{ij})$ 有 $m$ 个块行，$R=(R_i)_{i=1}^m$ 是一条相容的新块列。写
$$
 s=p/2,\qquad C=C_p(W)=(\|W_{ij}\|_p),\qquad
 P=CC^T,\qquad r=C_p(R),\quad \rho=r^Tr .
$$
若 $\rho=0$，则 $R=0$，所有增量都是零。下设 $\rho>0$。对 $r_i>0$ 置
$\lambda_i=(Pr)_i/r_i\ge0$。有
$$
 \boxed{\ 
 \|[W,R]\|_p^p-\|W\|_p^p
 \le\sum_{r_i>0}\frac{r_i^2}{\rho}
 \big((\lambda_i+\rho)^s-\lambda_i^s\big)
 \le(\lambda_*+\rho)^s-\lambda_*^s,\quad
 \lambda_*=\frac{r^TPr}{\rho}.\ } \tag{1}
$$
若 $Pr=\lambda r$，特别是 $r$ 在非负对称阵 $P$ 的 Perron 方向，则
$$
 \boxed{\ 
 \|[W,R]\|_p^p-\|W\|_p^p
 \le \|[C,r]\|_p^p-\|C\|_p^p
 =(\lambda+\rho)^s-\lambda^s .\ } \tag{2}
$$
这包括 $\lambda=0$；若 $P$ 可约，不要求该特征值为全局最大。特别地，凡基表已有上界，沿这样的方向添列仍有上界。标量表本身给出 (2) 的等号。

## 2. 加权行支配与一般导数上界

先令 $1<s<2$。给任意严格正的实向量 $w$，定义
$$
 E_i(w)=\sum_{j:C_{ij}>0}
 \frac{(C^Tw)_j}{w_i C_{ij}}W_{ij}W_{ij}^* .
$$
则
$$
 WW^*\preceq \bigoplus_i E_i(w),\qquad
 \|E_i(w)\|_s\le\frac{(Pw)_i}{w_i}. \tag{3}
$$
前者因对每列 $j$，在任意分块向量 $(\xi_i)$ 上，
$$
 \left\|\sum_i W_{ij}^*\xi_i\right\|_2^2
 \le (C^Tw)_j \sum_{i:C_{ij}>0}
       \frac{\|W_{ij}^*\xi_i\|_2^2}{w_i C_{ij}} .
$$
若该列为零，两端皆零。这是普通加权 Cauchy。后者由 Schatten 三角不等式和 $\|W_{ij}W_{ij}^*\|_s=C_{ij}^2$。

由 Löwner–Heinz（指数 $0<s-1<1$）及迹 Hölder，
$$
 \begin{aligned}
 \operatorname{tr}R^*(WW^*)^{s-1}R
 &\le \sum_i\operatorname{tr}R_iR_i^* E_i(w)^{s-1}\\
 &\le\sum_i r_i^2\,\|E_i(w)\|_s^{s-1}
 \le\sum_i r_i^2\left(\frac{(Pw)_i}{w_i}\right)^{s-1}.
 \end{aligned}\tag{4}
$$
只在输出行支配里用 $w=r+\epsilon\mathbf 1$，令 $\epsilon\downarrow0$。若 $r_i>0$，右端相应项趋于 $r_i^2\lambda_i^{s-1}$；若 $r_i=0$，该项对每个 $\epsilon$ 都为零，即便将 $r_i^2$ 放大为 $w_i^2$ 也只有 $O(\epsilon^{2-(s-1)})=O(\epsilon^{3-s})\to0$，因 $(Pw)_i$ 有界。故
$$
 \operatorname{tr}R^*(WW^*)^{s-1}R
 \le \sum_{r_i>0} r_i^2\lambda_i^{s-1}. \tag{5}
$$
这里未要求 $Pr$ 的零位和 $r$ 一致，也不用 $WW^*$ 的逆。

## 3. 积分、端点和 Perron 特例

令 $A(u)=WW^*+uRR^*$，$0\le u\le1$。由 $s>1$ 时迹幂一阶微分，
$\frac{d}{du}\operatorname{tr}A(u)^s=s\operatorname{tr}R^* A(u)^{s-1} R$；
在零谱处可用 $(z_+)^s$ 的 $C^1$ 延拓。将 (5) 的基表换成 $[W,\sqrt u R]$，其标量 Gram 为 $P+u rr^T$，所以
$$
 \frac{d}{du}\operatorname{tr}A(u)^s
 \le s\sum_{r_i>0}r_i^2(\lambda_i+u\rho)^{s-1} . \tag{6}
$$
积分给 (1) 的第一式。第二式因 $z\mapsto(z+\rho)^s-z^s$ 在 $z\ge0$ 凹，且 $\sum_{r_i>0}r_i^2\lambda_i/\rho=\lambda_*$。

端点 $p=2$ 的增量恒为 $\rho$，即 (1)(2) 都取等；不在零谱处写 $0^0$。$p=4$ 时用 (3) 本身即为指数一的序比较，(4) 用 $s=2$ 的 Hölder，极限中 $3-s=1$；(6) 是二次多项式的导数估计，第二个增量函数已为仿射。

若 $Pr=\lambda r$，则全部在用的 $\lambda_i=\lambda$，且 $P+rr^T$ 只把方向 $r$ 上的谱值 $\lambda$ 改为 $\lambda+\rho$，给出 (2)。若 $\lambda=0$，还可直接看出 $C^Tr=0$，非负性迫 $r_i>0$ 的行中 $W_{ij}=0$ 对所有 $j$ 成立。因此 $W^*R=0$，增量为 $\|R\|_p^p\le(\sum r_i^2)^s$，同样符合 (2)。

## 4. 对 MI-01 三列的应用和限制

在两块行、三个块列的原问题中，若某一非零标量列 $r$ 是**整表**压缩 Gram 的特征向量，则删去此列后的标量 Gram $P$ 仍以 $r$ 为特征向量。若另外两列满足 [U33](U33-two-column-small-support.md) 的有效维数条件，则整表有 $2\le p\le3$ 上界；被删列的实际列宽不限。特别地，两条输出支持各为二时，U34 的三斜率严格极值不可能有一条标量列是压缩 Gram 的 Perron 向量。如果三条斜率不同且有混合列，Perron 方向严格夹在两个端方向之间，所以这只检查中间斜率。

不能把 (1) 的 Rayleigh 上限直接代替 (2) 的标量增量。实际方向不为特征方向时，由标量谱测度的 Jensen 不等式，
$$
 \frac{d}{du}\operatorname{tr}(P+u rr^T)^s
 = s r^T(P+u rr^T)^{s-1} r
 \le s\rho(\lambda_*+u\rho)^{s-1},
$$
方向与 (6) 一样，不能靠它消去差额。更一般的 (4) 允许在每个 $u$ 另行选择 $w$，属于估计的自由度，不是任意斜率的列比较。
