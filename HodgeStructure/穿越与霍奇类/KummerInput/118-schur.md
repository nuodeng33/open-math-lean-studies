# 任意 Schur 函子核的四阶矩有两条锐界

这里给出 [117 式 (2)](./117-reserve.md) 的一整类来源。以下计算在有理上同调进行，不要求 Schur 函子也给导出等价。

## 一　命题

设 $r\ge2$，原始曲面核去中心后的每秩陈表为
$$
      1-p_x-p_y-\Gamma/r+(1+r^{-2})p_xp_y ,
           \qquad \Gamma^2=22p_xp_y .
$$
取任一非一维不可约代数表示 $\mathbb S_\lambda$ 作用到秩 r 丛上，行列式扭只改首类。则新丛去中心后的每秩表为
$$
       1-c(p_x+p_y)-\kappa\Gamma+b p_xp_y,
                          \qquad \kappa=c/r,\quad c\ge1.
$$
有锐界
$$
 \boxed{\qquad
           (c-\kappa)^2+2\kappa
                    \le b\le (c+\kappa)^2-2\kappa .
       \qquad}                                                        \tag{1}
$$
左边取等恰为外幂。右边在 $r\ge4$ 时取等恰为对称幂或其对偶，在 $r=2,3$ 时恒取等。均允许行列式扭转。

用 [119](./119-schur.py) 可独立枚举 126 份小表示的 31,166 个含重数权，逐个检查两个界及取等分类。一般证明如下。

按 [117](./117-reserve.md)，$A=B=c-1,E=b-c^2$，故 (1) 等价于 $|E-\kappa^2|\le2\kappa\sqrt{AB}$。换一份不可约表示可改变点费用和绝对倍率，但按该项相加的两行归一强度仍受原来的上界控制。

## 二　下界来自整数差

基本表示的去中心形式陈根为 $X_i$。记 $p_j(x)=\sum_i x_i^j$。由假设
$$
 \sum_i X_i=0,\qquad
 p_2(X)^2=8(r^2+11)p_xp_y,\qquad
 p_4(X)=24(r+1/r)p_xp_y .
$$
表示的每一枚权去掉坐标均值后写成 $a=(a_1,\ldots,a_r)$。按重数取均匀期望，置 $s=p_2(a)$，$g=p_4(a)$。经坐标置换平均，
$$
 c=\frac{r}{r-1}\mathbb E s,\qquad
 b=\mathbb E\left[\left(1+\frac6{r(r-1)}\right)s^2+
                                      \frac{2g}{r-1}\right].        \tag{2}
$$
为核对第二式，写 $U=p_4(X)$，$V=p_2(X)^2$。按相等型 $4,31,22,211,1111$，$(\sum_i a_i X_i)^4$ 的置换均值依次给出
$$
 \frac{gU}r+
 \frac{4gU+3(s^2-g)(V-U)}{r(r-1)}
 +\frac{6(2g-s^2)(2U-V)}{r(r-1)(r-2)}
 +\frac{(3s^2-6g)(3V-6U)}{r(r-1)(r-2)(r-3)} .
$$
分母为零的项按不存在该指标型省略。代入 U,V 后除以二十四即得 (2)。当 $r=2,3$ 用 $2g=s^2$ 单独化简，仍给同一个公式。

有 $\sum_{i<j}(a_i-a_j)^4=rg+3s^2$ 及 $\sum_{i<j}(a_i-a_j)^2=rs$。记 $d_{ij}=a_i-a_j\in\mathbb Z$。因 $c-\kappa=\mathbb E s$，得到精确分解
$$
 b-(c-\kappa)^2-2\kappa
       =\operatorname{Var}(s)
         +\frac2{r(r-1)}\mathbb E\sum_{i<j}
                         d_{ij}^2(d_{ij}^2-1).                    \tag{3}
$$
各项非负。取等时最高权的任两坐标之差也只能是零或正负一，故为某个外幂的权加共同整数。外幂的权是同一个置换轨道，确实取等。

## 三　用最高权表示上界缺口

将最高权减坐标均值后仍记为 $\lambda$，取降序，$\rho_i=(r+1)/2-i$，$l=\rho+\lambda$，$K=p_2(l)-p_2(\rho)$。令
$$
 a_r=\frac{r^2-3r+3}{r(r-1)},\qquad b_r=\frac{(r-1)^2}2 .
$$
有
$$
 \begin{aligned}
 c&=\frac{r}{r^2-1}K,\\
 (c+\kappa)^2-2\kappa-b&=
   \frac{2}{r(r^2-1)}
        \left[a_r K^2+b_r K-
                    \bigl(p_4(l)-p_4(\rho)\bigr)\right].           \tag{4}
 \end{aligned}
$$

先说明由有限个最高权就能验证这两个恒等式的原因。用 [Weyl 交替行列式公式](https://ocw.mit.edu/courses/18-755-lie-groups-and-lie-algebras-ii-spring-2024/mit18_755_s24_lec03.pdf#page=1)，去中心后除维数的特征标，是
$$
 \frac{\det(e^{l_i X_j})/(\Delta(l)\Delta(X))}
      {\det(e^{\rho_i X_j})/(\Delta(\rho)\Delta(X))}
$$
在 $X=0$ 的形式展开。分子、分母的最低项是同一个非零常数，因为行列式最低次数使用指数 $0,\ldots,r-1$ 各一次。分子的 X 齐 j 次是 l 的对称齐 j 次多项式，由展开行列式及交替式可除 Vandermonde 即得。因此 c 只用常数和 $p_2(l)$。四次系数只用常数、$p_2(l),p_2(l)^2,p_4(l)$，因为 $p_1(l)=0$，分母的一次为零，故三次不会乘一次进入四次。

对称幂 $\lambda=t\omega_1$，其中 $\omega_i$ 是前 i 个坐标为一的指示向量减共同均值。用生成函数 $\prod_i (1-u e^{X_i})^{-1}$。令 $D_t=\binom{r+t-1}t$，则
$$
 \begin{aligned}
 D_t c&=[u^t]\frac{ru}{(1-u)^{r+2}},\\
 D_t b&=[u^t]\frac{(r+1/r)u(1+4u+u^2)+(r^2+11)u^2}
                  {(1-u)^{r+4}} .
 \end{aligned}
$$
第一式是线性二矩项，第二式由四矩及二矩平方两项得到。提取系数给出 $c=t(t+r)/(r+1)$ 和 $b=(c+\kappa)^2-2\kappa$。沿这条线有 $K=t(t+r)(r-1)/r$，$p_4(l)-p_4(\rho)=a_r K^2+b_r K$，故第一式及第二式在整条线上成立。第一式已由次数和两点确定。$r=2,3$ 时恒有 $2p_4(l)=p_2(l)^2$，所以第二式也全部确定。

$r\ge4$ 时，仍可能相差一个只依赖 r 的倍数乘方括号，因为减去 $p_4(l)$ 的那一项以后，只剩 K 的二次式在无穷多个 K 上为零。取 $\lambda=\omega_2$。由 (2) 外幂有 $c=2(r-2)/(r-1)$，由 (3) 左界取等，故第二行左边为 $4\kappa(c-1)=8(r-2)(r-3)/(r(r-1)^2)$。直接代入方括号为 $4(r+1)(r-2)(r-3)/(r-1)$。由此得所写常数。

非平凡 $\lambda=\sum_{i=1}^{r-1}g_i\omega_i$ 中 $g_i$ 是非负整数。因 $\langle\omega_i,\omega_j\rangle=i(r-j)/r>0$ 对 $i\le j$，且 $2\langle\omega_i,\rho\rangle=i(r-i)$，K 的最小正值就是 $(r^2-1)/r$。因此 $c\ge1$。

## 四　每个简单根间距的系数都非负

只需 $r\ge4$。把 (4) 方括号按非负实变量 $g_i$ 展开，依次数分别证明非负。

四次部分为 $a_r p_2(\lambda)^2-p_4(\lambda)$。写 $G_{ij}=\langle\omega_i,\omega_j\rangle$，将四次齐式对称极化。对 $1\le i\le j\le k\le l'\le r-1$ 令 $u=2j+k-3jk/r$，则
$$
 \begin{aligned}
 G_{ij}G_{kl'}+G_{ik}G_{jl'}+G_{il'}G_{jk}&=G_{il'}u,\\
 \sum_p\omega_{i,p}\omega_{j,p}\omega_{k,p}\omega_{l',p}
                                      &=G_{il'}(1-u/r).
 \end{aligned}
$$
第二式可将两枚中间指示量相乘，用
$\omega_j\omega_k=(1-k/r)\omega_j-(j/r)\omega_k+(j/r)(1-k/r)$
逐坐标代入。故极化值为
$$
                 G_{il'}\left(\frac{ru}{3(r-1)}-1\right)\ge0 .
$$
因固定 k 时 u 对 j 线性，只需查 $j=1,k$，分别用 $2+k(1-3/r)\ge3(r-1)/r$ 和 $3k(r-k)/r\ge3(r-1)/r$。三次部分恰为这一极化取三份 $\lambda$、一份 $\rho$ 的四倍。因 $\rho=\sum_i\omega_i$，三次系数也都非负。

二次部分在 $\omega_i,\omega_j$，$i\le j$ 上的极化值除 $G_{ij}$，等于
$$
        r a_r j(r-i) -(r-1)-r^2+3ri-2i^2+rj-2j^2 .
$$
此式由 $\sum_p\omega_{i,p}\rho_p^2=i(r-i)(r-2i)/6$ 代入即可。固定 i 对 j 为凹函数，故只需看 $j=i,r-1$。对角值为 $(r a_r+4)(i(r-i)-(r-1))$，非负。末边又对 i 为凹函数，除对角以外只须查 $(1,r-1)$，给出 $(r-1)(r-2)(r-3)>0$。

一次部分在 $\omega_i$ 上为
$$
                   i(r-i)(i-1)(r-i-1).
$$
由 $\sum_p\omega_{i,p}\rho_p^3=i(r-i)((r-i)^2+i^2-1)/8$ 直接相减。常数项零。若总和取等，一次项先迫使仅第一或最后一枚间距可非零。二次混合项 $(1,r-1)$ 再迫使这两枚间距不可同时非零，故只能取行对称幂或其对偶。反向已在第三节给出。证毕。

## 五　对实际核的限制

(1) 的左界用到了权差的整性，右界用到了同一不可约表示的全部权同时出现。若先取一个任意可约直和，权差仍整，但不同分量的中心、二次和四次期望需要重算，不能直接套用上界。尤其若拿张量积的总表试出 (2) 被违反，应先查它是否在给定曲面上还是一份不可约核。这个结论也没有断言所有曲面核都必须来自一份 Schur 函子。
