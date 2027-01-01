# 445　每过一份复线测量，Wirtinger 超额至多乘余向量范数的平方

从 [444](./444-rational-graphs.zh.md) 的几何问题取出线性部分。设 $V$ 是有限维 Hermitian 空间，$g$ 为实度量，$\omega(v,w)=g(Jv,w)$。对有向简单实 $2d$ 向量 $\xi$，定义
$$
                    e_g(\xi)=|\xi|_g-(\omega^d/d!)(\xi).
$$
Wirtinger 不等式给 $e_g\ge0$，零向量也按零。允许半正 Hermitian 型时经连续延拓作同一定义。这里**不对第二项加绝对值**。负定向的复平面不能被当作零超额。

## 一　一次复秩一改变

取复线性余向量 $\ell:V\to\mathbf C$，写 $\alpha=\mathrm{Re}\,\ell,\ \beta=\mathrm{Im}\,\ell$。用
$$
             g_t=g+t(\alpha^2+\beta^2),\qquad
             \omega_t=\omega+t\,\alpha\wedge\beta .
$$
先令 $\|\ell\|=1$，则 $t\ge-1$ 时半正。设 $\xi\ne0$ 的实张成平面上，$\alpha^2+\beta^2$ 相对 $g$ 至多两枚非零特征值，补零记为 $a,b$，均在 $[0,1]$。有
$$
    e_{g_t}(\xi)=|\xi|_g\sqrt{(1+ta)(1+tb)}
                -(\omega^d/d!)(\xi)
                -t\,(\alpha\wedge\beta\wedge\omega^{d-1}/(d-1)!)(\xi).
$$
这是凹函数，因为平方根项的二阶导数为
$$
                 -\frac{(a-b)^2}{4((1+ta)(1+tb))^{3/2}} .
$$
因此在零点的导数至多 $e_g(\xi)-e_{g_{-1}}(\xi)\le e_g(\xi)$。另一方面，按先 $\alpha$ 再 $\beta$ 的测试次序定义
$$
       \theta\big((\alpha\wedge\beta)\mathbin{\lrcorner}\xi\big)
                                    =(\alpha\wedge\beta\wedge\theta)(\xi).
$$
该收缩是核平面上的有向简单向量，或零，范数恰为 $\sqrt{ab}|\xi|_g$。所以导数至少为它的超额，由 $(a+b)/2\ge\sqrt{ab}$。合并并按 $\ell$ 的范数缩放得到
$$
    0\le e_g\big((\alpha\wedge\beta)\mathbin{\lrcorner}\xi\big)
                 \le \|\ell\|^2\, e_g(\xi).                                    \tag{1}
$$
$2d=2$ 时零次向量按标量及其绝对值计算，仍成立。对任意长度的复线性余向量表逐次应用 (1)，常数就是各平方范数的积。若愿意先在表中减去前面行的复线性组合，复体积余形式不变，所以还可改用 Gram 行列式。

## 二　度量投影只减少超额

上述导数下界给出沿任何半正复秩一添加方向，超额单调不减；可在每个正定点重新作同一计算。分解成秩一之和再取极限，得到
$$
                       g'\le g\quad\Longrightarrow\quad
                       e_{g'}(\xi)\le e_g(\xi).
$$
因此对任一复线性收缩 $P$，有 $e(P_*\xi)\le e_g(\xi)$，因为左边即由半正拉回度量定义。此处包括降秩的投影，不要求它在某个实切平面上仍为单射。

两条估计只对有向简单向量作，随后逐点积分。不会将两个定向相反的流相减后的超额估成各自正定向的超额之和。
