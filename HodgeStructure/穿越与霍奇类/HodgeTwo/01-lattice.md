# 01　含偶可除向量时四次整霍奇格的生成式

本文只讨论复光滑射影 $K3^{[2]}$ 型四维簇 $X$。作从某个希尔伯特平方平行移动得到的标记

$$
L=H^2(X,\mathbb Z)=\Lambda\perp\mathbb Z\delta,\qquad
\Lambda=U^{\oplus3}\perp E_8(-1)^{\oplus2},\qquad (\delta,\delta)=-2 .
$$

括号表示 Beauville–Bogomolov 形式，$Q(x)=(x,x)/2$，$q^\vee$ 为其逆矩阵对应的四次类。设 $N=\mathrm{NS}(X)$，$T=N^\perp$。本组假设

$$
\operatorname{End}_{\rm Hdg}(T_\mathbb Q)=\mathbb Q,\qquad
u\in N,\quad u\equiv\delta\pmod{2L}.
\tag{1}
$$

后一条件等价于 $N$ 含一枚在 $L$ 中可除度为二的本原向量。确实，$L/2L$ 的双线性型根基只有 $\bar\delta$ 一条线。若给定 $u$ 非本原，只须除掉奇数公因子。实际计算中 $u$ 本身无需本原。写 $u=\delta+2h$，有 $Q(u)\equiv-1\bmod4$。

## 1　已知环关系及格指标

四个二次类的积分是三种配对乘积之和。由此
$\int_X q^\vee xy=25(x,y)$，且
$q^\vee=q^\vee_\Lambda-\delta^2/2$。杯积给
$\mathrm{Sym}^2 L_\mathbb Q=H^4(X,\mathbb Q)$。
采用以下整生成元

$$
s_v=\frac{v^2}{8}+\frac{q^\vee}{20},\qquad
y_v(w)=\frac{w^2-wv}{2},\qquad v\equiv \delta\bmod 2L,\quad w\in L .
$$

从 $v=\delta$ 出发可用 [rStation 第 84 份研究，命题 3.2](https://rstation.ai/problems/hodge_conjecture/papers/84) 的生成式。对 $w\in\Lambda$，其生成元 $\gamma_\delta(w)$ 与 $y_\delta(w)$ 相差 $Q(w)s_\delta$。后一类的整性也见 [Belmans–Hotchkiss，引理 11](https://arxiv.org/pdf/2608.09436#page=8) 中对 $y_\delta$ 的证明。$s_\delta$ 是希尔伯特平方中包含一固定点的长度二子概形之曲面类的平行移动。由 $y_\delta(w+\ell\delta)-y_\delta(w)=\ell w\delta+\binom{\ell}{2}\delta^2$，取 $w\in L$ 均可。

这里补足指标的手算。设 $r=\mathrm{rk}\,L=23$，先在有理正交基上记格矩阵为 $\mathrm{diag}(d_i)$。交阵的混积部分有对角元 $d_i d_j$（$i<j$），平方部分为 $\mathrm{diag}(d_i)(2I+\mathbf1\mathbf1^t)\mathrm{diag}(d_i)$。于是整基上的行列式为
$2^{r-1}(r+2)\det(L)^{r+1}$，换基次数来自 $\det(\mathrm{Sym}^2 M)=\det(M)^{r+1}$。因 $|\det L|=2$，整四次格的幺模性给出指数 $5\cdot2^{23}$。而

$$
s_\delta=\frac{\delta^2+q^\vee_\Lambda/2}{10}
$$

模 $\mathrm{Sym}^2 L$ 恰为十阶，$q^\vee_\Lambda/2$ 的整性来自偶幺模性。在 $\Lambda$ 的基上，二十二个 $y_\delta$ 的 $\delta$ 混合项分别有一个独立的半分母。所以这些生成元给满指数。

最后 $s_u-s_\delta=(h^2+h\delta)/2=y_\delta(h)+h\delta$，$y_u(w)=y_\delta(w)-wh$。因此
$$
H^4(X,\mathbb Z)=\mathrm{Sym}^2L+\mathbb Zs_u+\sum_{w\in L}\mathbb Zy_u(w).
\tag{2}
$$

## 2　从整上同调截出整霍奇格

记 $\mathcal H=H^4(X,\mathbb Z)\cap H^{2,2}(X)$。则
$$
\boxed{\mathcal H=\mathrm{Sym}^2N+\mathbb Zs_u+\sum_{n\in N}\mathbb Zy_u(n).}
\tag{3}
$$

先看有理数域。$N_\mathbb Q\otimes T_\mathbb Q$ 没有有理霍奇类，$\mathrm{Sym}^2T_\mathbb Q$ 的霍奇类由假设 (1) 和配对仅有逆形式的一维。故可写
$K=R+cq^\vee$，$R\in\mathrm{Sym}^2N_\mathbb Q$。由 (2)，另有 $K=P+y_u(w)+d s_u$，其中 $P\in\mathrm{Sym}^2L$，$d\in\mathbb Z$。已用 $y_u(x+y)-y_u(x)-y_u(y)=xy$。

取本原 $t\in T$，在对称代数上作收缩
$\iota_t(xy)=(t,x)y+(t,y)x$。于是
$$
\iota_t(2K-2d s_u)=(4c-d/5)t\in L.
$$
这给 $4c-d/5=k\in\mathbb Z$，从而 $20c=d+5k$。令
$$
W=K-20c\,s_u=P+y_u(w)-5k s_u\in\mathrm{Sym}^2N_\mathbb Q .
$$
由于 $10s_u=\delta^2+5h\delta+5h^2+q^\vee_\Lambda/2$ 整落在对称平方，$2W\in\mathrm{Sym}^2N$。这里及下文都用到 $N$ 本原，故可取扩充至 $L$ 的整基。

在 $\bar L/\mathbb F_2\bar\delta\simeq\Lambda/2\Lambda$ 中考察 $2W$ 的像。将对称平方元素看作其对偶空间上的二次函数，取极化双线性型。$\overline{w^2-wu}$ 在此商上只剩平方，极化为零。$10s_u$ 的极化则来自 $q^\vee_\Lambda/2$，矩阵正是 $\Lambda$ 交阵的逆模二，秩为二十二。另一方面，$2W$ 属于 $\mathrm{Sym}^2N$，其投影的极化秩至多为 $\mathrm{rk}\,N-1\le20$。故 $k$ 偶。

再投影到 $L/(N+2L)$ 的对称平方，$2W$ 及 $10k s_u$ 的像为零，得到 $\bar w^2=0$。向量空间的对称代数无零因子，故 $w\in N+2L$。取 $w=n+2z$，则 $y_u(w)-y_u(n)=2nz+2z^2-zu$ 整，$5k s_u$ 也属于 $\mathrm{Sym}^2L$。所以 $W-y_u(n)\in\mathrm{Sym}^2L\cap\mathrm{Sym}^2N_\mathbb Q=\mathrm{Sym}^2N$。反向包含显然，(3) 得证。

## 3　超越配对的像理想

对 $K\in\mathcal H_\mathbb Q$ 定义 $\lambda(K)$ 满足
$\int_X Ktz=\lambda(K)(t,z)$，其中 $t\in T$，$z\in L$。式 (3) 给出

$$
\lambda(nn')=(n,n'),\quad
\lambda(s_u)=\frac{Q(u)+5}{4},\quad
\lambda(y_u(n))=Q(n)-\frac{(n,u)}2.
$$

把像理想写成 $\lambda(\mathcal H)=\lambda_0\mathbb Z$。若 $n_i$ 是 $N$ 的任意整基，则

$$
\lambda_0=\gcd\left(\frac{Q(u)+5}{4},\
 Q(n_i)-\frac{(n_i,u)}2,\ (n_i,n_j)\ \text{对所有 } i,j\right).
\tag{4}
$$

这里 $(n_i,n_j)$ 包括对角项。整类 $24s_u-3u^2=6q^\vee/5$ 和 $40s_u-5u^2=2q^\vee$ 的 $\lambda$ 分别为三十和五十。因此 $\lambda_0\mid10$。即使放宽 (1) 的自同态假设，右侧生成的子格仍给这些可构造的校正值，但本节没有在该情形下证明穷尽性。
