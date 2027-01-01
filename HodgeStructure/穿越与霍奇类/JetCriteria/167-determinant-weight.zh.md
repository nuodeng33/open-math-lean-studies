# 用分支 Euler 数求出每个行列式的 Hodge 圆权

取[第 165 份](./165-prime-middle.zh.md)的任一光滑参数。记
$$
     m_i=\sum_{p+q=n}(p-q)\dim H^{p,q}(Y)_{\zeta^i}.
$$
它是 Hodge 圆在 $\det V_i$ 上的权，若采用反向圆则统一反号。用拉回作用 $\sigma^*$ 和权 $p-q$，有精确公式
$$
       \boxed{\quad
            m_i=(-1)^n\,\frac{2i-\ell}{\ell}\,\chi_{\mathrm{top}}(D)
                  \qquad(1\le i<\ell). \quad}                        \tag{1}
$$

## 1. 只在所有型之和处求一次导数

取 $u=\zeta^j\ne1$，定义
$$
 B_j(y)=\sum_{p,q}(-1)^q y^p
            \operatorname{tr}\big((\sigma^j)^*|H^{p,q}(Y)\big).
$$
固定部只有分歧除子 $D$。由等变全纯 Lefschetz 公式，记 $x=c_1(M|_D)$，$\alpha_k$ 为 $TD$ 的 Chern 根，则
$$
 B_j(y)=\int_D
       \prod_{k=1}^{n-1}
          \frac{\alpha_k(1+y\exp(-\alpha_k))}{1-\exp(-\alpha_k)}
           \ \frac{1+y u\exp(-x)}{1-u\exp(-x)} .
$$
法向坐标按拉回取 $u$。令 $T_j=-B'_j(-1)$。在 $T_j-T_{-j}$ 中，落到切向因子的导数全抵消，因为法向比值在 $y=-1$ 恒为一。落到法向的导数已经乘上顶次类 $c_{n-1}(TD)$，故只用其常数项。因此
$$
       T_j-T_{-j}=-\frac{1+u}{1-u}\,\chi_{\mathrm{top}}(D).
$$

在上同调侧，由共轭对称和中次集中，左边是 $(-1)^n\sum_{i=1}^{\ell-1} m_i u^i$。而
$$
         \sum_{i=1}^{\ell-1}(2i-\ell)u^i
                     =-\ell\frac{1+u}{1-u}.
$$
此式用有限几何级数求导即可。在 $u=1$ 两边要比较的系数和都为零，故离散 Fourier 反演给出 (1)。

## 2. 整份范数一环面

$D$ 的 Euler 数由伴随和 Gauss–Bonnet 为
$$
        \chi_{\mathrm{top}}(D)=
         \sum_{a=1}^n(-1)^{a-1}\ell^a
                 \int_X c_1(M)^a c_{n-a}(TX).
$$
故对充分大 $\ell$ 它非零，且确能被 $\ell$ 整除。

设 $K=\mathbb Q(\zeta)$，$T$ 为相对最大全实子域的范数一环面，即在 $\operatorname{Res}_{K/\mathbb Q}\mathbf G_m$ 内满足 $t\bar t=1$。由交型配对，对全部非平凡部分取 $K$ 行列式，给出 Hodge 群到 $T$ 的映射。其像的有理余字符至少包含向量 $(m_i)$ 的全部 Galois 轨道。在 $(\mathbb Z/\ell)^\times$ 的正则表示中，$T$ 的余字符是全体奇函数。对任一奇乘法字符 $\chi$，有
$$
          \sum_{i=1}^{\ell-1}(2i-\ell)\chi(i)
               =2\sum_{i=1}^{\ell-1}i\chi(i)\ne0 .
$$
最后一步即奇本原 Dirichlet 字符的第一广义 Bernoulli 数非零，见 [Acta Arithmetica 第 1 页的公式及说明](https://www.impan.pl/shop/publication/transaction/download/product/82820#page=1)。素数模的奇字符必本原。因此 (1) 中向量的轨道在每个奇特征线上都有非零投影，恰张满 $T$ 的余字符。行列式像遂为整个 $T$。

此处若只知道某个权非零，通常只能保证环面的一部分。要消掉任意高次张量中的联合行列式，还需要刚才所有奇字符的非零性。
