# U27：按单行局部负点数分类，排除三负点并统一角约束

**范围。** 继续 [U18](U18-degenerate-projection-hyperbola.md) 至 [U23](U23-balanced-Perron.md) 的退化投影路线，$2<p<3$，两个正混合列，四个可逆二阶块，严格上界全局极值，$C>0,\det C>0$。按 U20 选择 $x<1$ 的轴为 $Z$，另一轴为 $cZ^{-1}$，其中 $c\ne0$。若 $x,y$ 均小于一，任一轴均可。以下结论也可在 [U26](U26-dual-pairing-cubic.md) 排除独立投影后使用。未排除全部余支，经典证明，未 Lean。

## 1. 局部负点数与三负点的矛盾

令 $m$ 为总 $Z$ 的负特征值个数，$n$ 为任一块行中两个局部 $Z$ 的负点总数（也等于任一块列中的相应个数）。由 U20 §§1–2，
$$
 n=m-\mathbf 1_{\{c>0\}},\qquad
 \operatorname{sgn}\det T=(-1)^m,\qquad
 p_{ij}(0)=-\lambda_i\mu_j D_{ij,2}/D_{ij,1}.
\tag{1}
$$
沿用 U20、U23 的传递系数 $\lambda_i,\mu_j\ne0$ 及实归一化外 Gram 非对角元 $m_i,n_j$。局部 $Z$ 在 $P_i e_2$ 上的二次型符号为 $\operatorname{sgn}(\lambda_i m_i)$，右侧在 $U_j e_2$ 上的为 $\operatorname{sgn}(\mu_j n_j)$。

本篇只从 [U24](U24-independent-outer-order.md) §3 使用下述**不要求独立投影**的命题：若四格可逆、压缩梯度 $g_{\mathcal D}<g_{\mathcal O}$ 对所有对角、非对角配对均成立，单格系数按 U10 (1) 定义，且 U10 的实共振矩阵有非零核，则不可能两个对角 $\ell$ 都严格大于两个非对角 $\ell$。确实此时由 U11 的单格形状比较，对角与非对角间 $\tau$ 的差严格超过 $\ell$ 的正差；U24 §3 对正逆矩阵作两次逐项严格比较，迫共振矩阵可逆。该论证没有用到 U16 的乘积式、全局插值系数 $h$ 或 U24 §§1–2。这里 $g$ 的严格次序由 U11 (1) 给出，非零核由 U10、U11 给出。

若 $n=3$，由 U20 的颜色顺序，两对角局部矩阵均负定、两非对角均不定。故 $\lambda_1,\lambda_2$ 异号，$\mu_1,\mu_2$ 异号，且 $\lambda_i\mu_i<0$。两对角格负定给出 $\lambda_i m_i<0,\ \mu_i n_i<0$。所以 $m_1,-m_2$ 非零同号，$n_1,-n_2$ 非零同号，且前后两对互为反号。写
$$
 \ell=\begin{pmatrix}a&b\\ c_1&d\end{pmatrix},\qquad
 \tau=\begin{pmatrix}A&B\\ C_0&D\end{pmatrix},\qquad
 U=\operatorname{diag}(b-a,c_1-d),\quad
 V=\operatorname{diag}(c_1-a,b-d).
$$
U10 的核等式为
$$
 U\binom{m_1}{-m_2}=\tau\binom{n_1}{-n_2},\qquad
 V\binom{n_1}{-n_2}=\tau^T\binom{m_1}{-m_2}.
\tag{2}
$$
故 $U,V$ 四个对角元全负，与上段命题矛盾。这同时排除 $c<0,m=3$ 及 $c>0,m=4$，后者已在 U23 排除。这里前者不需要两轴都小于一。

结合 U22、U23，余下如下，表中只列必要条件：
$$
\begin{array}{c|c|c|c}
 n&(c\text{ 的符号},m)&Z_{\mathcal D}&Z_{\mathcal O}\\ \hline
 0 &(+,1)&\text{正定}&\text{正定}\\
 1 &(-,1),(+,2)&\text{不定}&\text{正定}\\
 2 &(-,2),(+,3)&\text{不定}&\text{不定}
\end{array}
$$

## 2. 一负点的共同核与角约束

若 $n=1$，非对角格正定，故 $\lambda_i m_i>0,\mu_j n_j>0$。式 (1) 给 $\lambda_1,\lambda_2$ 异号，$\mu_1,\mu_2$ 异号，且 $\lambda_i\mu_i>0$。故 (2) 两个向量可同时取逐项正，$U,V$ 均正定。于是 U10 的共振阵半正定且恰有一维核：用正核作对角合同便成正边权四环 Laplacian。特别地
$$
 \max(a,d)<\min(b,c_1).
$$
定义
$$
 E_i=\ell_{ij}+\tau_{ij}n_j/m_i,\qquad
 F_j=\ell_{ij}+\tau_{ij}m_i/n_j .
$$
由 (2)，右边分别与 $j$、$i$ 无关。对局部 $\Theta$ 边际的两个正谱值记 $\alpha_{ij}\ge\beta_{ij}$，不与双曲线的 $Z$ 谱点混同。下面证明
$$
 E_i,F_i>\ell_{ii},\qquad
 \beta_{ij}\le E_i,F_j\le\alpha_{ij}\quad(i\ne j).
\tag{3}
$$
第一式由 $m_i n_i>0$ 立即成立；第二式不同于 U23 §3 的双不定格。

对任一正定局部 $Z$ 取两谱点 $0<r<s$，对应 $T_{ij}$ 奇异值为 $\sigma_r,\sigma_s$。沿用 U20 的 $l_i,l'_j,\xi_i,\xi'_j$，故
$$
 r<l_i,l'_j<s,\qquad (l_i-r)(s-l_i)=\xi_i^2>0,\qquad l_i/\xi_i=m_i ,
$$
右侧同理。令
$$
 J=\frac{s-r}{2\sqrt{rs}},\qquad
 q(h)=\frac12\log\frac{s(h-r)}{r(s-h)} .
$$
由 U20 §3 局部奇异值公式 $\sigma_z^2 A_i B_j(z-l_i)(z-l'_j)=z^2 d_{ij}^2$ 取比，
$$
 \log(\sigma_s/\sigma_r)=q(l_i)+q(l'_j),\qquad
 \cosh q(l_i)=|m_i|J,\quad \cosh q(l'_j)=|n_j|J .
\tag{4}
$$
最后两式由半对数直接展开可得。因为 $|\partial_t\log\cosh t|<1$，有
$$
 \left|\log\frac{|m_i|}{|n_j|}\right|
 \le \big||q(l_i)|-|q(l'_j)|\big|
 \le |\log(\sigma_s/\sigma_r)| ,
$$
若 $|m_i|\ne|n_j|$ 则第一步严格。写 $R=\min(\sigma_s,\sigma_r)/\max(\sigma_s,\sigma_r)$，于是 $R\le|m_i/n_j|,|n_j/m_i|\le R^{-1}$。非对角格 $m_i n_j<0$，用 $\alpha=\ell-\tau R,\ \beta=\ell-\tau/R$ 即得 (3)。若两奇异值不同，则 (3) 中的非对角夹逼严格（绝对值相等时用 $R<1$ 即可）。

对角格的两个 $Z$ 点写作 $-r<0<s$。因 $\lambda_i m_i,\mu_i n_i>0$，有 $l_i,l'_i>0$。局部公式这次给出
$$
 \log(\sigma_s/\sigma_{-r})
 =\frac12\log\frac{s(l_i+r)}{r(s-l_i)}
 +\frac12\log\frac{s(l'_i+r)}{r(s-l'_i)}>0 .
\tag{5}
$$
因此对角格较大的 $\Theta$ 边际特征值必在正的 $Z$ 点上。这也给出了 $c<0,m=1$ 的额外全局排序：仍按 $z_1<\cdots<z_4$ 而非 $\theta$ 排序，$\theta(z_4)$ 是全局最大值。确实正支 $\theta(z)=a_0+z+c/z$ 严格递增；每个对角格的负点在 $z_1$ 右侧的负支、正点在 $(z_3,z_4)$，由 (5) 可知 $\theta(z_1)<\beta_{ii}<\alpha_{ii}<\theta(z_4)$。

## 3. 零负点的反向侧

若 $n=0$，所有局部 $Z$ 正定，故由 (1) 可选 $\lambda_i>0,\mu_j<0$，相应 $m_i>0,n_j<0$。此时不预设 $U,V$ 正定。仍定义 $E_i,F_j$，由每格 (4) 及两侧反号，每格都有
$$
 \beta_{ij}\le E_i,F_j\le\alpha_{ij}.
$$
例如同一行的两格 $\Theta$ 谱区间必须有交，列亦同。本篇只给出上述筛选条件，不声称其充分性。
