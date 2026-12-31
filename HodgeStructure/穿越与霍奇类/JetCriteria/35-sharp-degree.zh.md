# 每一个固定厚度上，行列式平方增长级确实达到

取
$$
 X=\mathbb P^p\times\mathbb P^p,\quad p\ge2,\qquad
 L=\mathcal O(1,1),\qquad
 \alpha=\sqrt2\,\sum_{i=0}^p(-1)^i u^i v^{p-i}.
$$
$u,v$ 是两个超平面类，规范与普通 de Rham Chern 特征一致。$\alpha$ 在代数数上有定义，乘 $u+v$ 为零，但不是 Betti 有理类。**它是检验代价的复数方向，不是一般有理霍奇猜想的反例。**

沿用[第 34 份](./34-determinant.zh.md)的行列式预算。对每个固定 $m\ge2$，有
$$
      \delta\,m d^2\ \le\ D_{d,m}(\alpha)\ \le\ C_m d^2
               \qquad(d\gg0).
$$
适用于全部正整数次数的尾部。上界中的 $C_m$ 暂无对 $m$ 的一致线性估计。

## 1　先固定一次截面

取双线性方程 $f=\sum a_{ij} x_i y_j$，系数在 $\overline{\mathbb Q}$，要求所有方形子式非零。存在性来自有限个非空稠密开条件。记 $B_1=(f=0)$。对每个正整数 $d$，
$$
 \varphi_d([x],[y])=([x_0^d:\cdots:x_p^d],[y_0^d:\cdots:y_p^d]),
 \qquad B_d=\varphi_d^{-1}(B_1).
$$
所有 $B_d$ 都光滑。确实在任意一对坐标支集 $I,J$ 上，若全部一阶导数为零，则非零向量 $(x_i^d)_{i\in I}$ 和 $(y_j^d)_{j\in J}$ 分别在 $A_{I,J}$ 的左核和右核中，违反子矩阵满秩。该证明也包括 $d=1$。

$\alpha$ 在 $B_1$ 上为零，由弱 Lefschetz 的对偶和 $L\alpha=0$ 即知。它在 $\overline{\mathbb Q}$ 上的滤过类同样限制为零，因为光滑射影截面的 Hodge 滤过上同调单射到普通上同调。因此可将 $\alpha$ 在 $X$ 上的绝对滤过原像先送到 $mB_1$，再从 $(mB_1,B_1)$ 的相对滤过群选原像，最后使用[第 1 份](./01-finite.zh.md)的负循环分解及 Goodwillie 比较。得到 $\xi_m\in K_0(mB_1)_\mathbb Q$，其复数底负循环第 $p$ 片就是 $\alpha|_{mB_1}$。这一步没有使用一次截面上的普通读数逆同构，故无需对 $B_1$ 另作高次假设。

## 2　拉回成全部次数

用固定的有限份全局生成丛表示 $\xi_m$，见第 14 份的 Koszul 论证。因 $\varphi_d^*L=L^d$，$\varphi_d^*\alpha=d^p\alpha$，所以
$$
                 d^{-p}\varphi_d^*\xi_m
$$
在 $mB_d$ 上给目标读数。这里 $d$ 已足够大，普通读数逆同构存在。

原来每份行列式都来自 $X$ 上某个 $\mathcal O(a,b)$，拉回后为 $\mathcal O(da,db)$。与 $H^{n-2}$ 在 $B_d$ 上的交数就是一次截面的 $d^2$ 倍。所有丛保持全局生成，允许的有理系数不计费，故得上界。下界为第 34 份的直接应用。

若改按第 33 份的光滑横向延拓分量最大次数计费，此构造仅自动给出 $O_m(d^{p+1})$。不能把行列式的匹配结果误读为横向延拓的平方下界已经达到。
