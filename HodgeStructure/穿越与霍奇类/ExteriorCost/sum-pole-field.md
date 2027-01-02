# 一个数域单位同时调整全部复嵌入。非紧性给双倍下界

沿 [357](./sum-pole-family.md) 的有理非平凡等型块 $M$，维数 $N=ad[F:\mathbf Q]$。实际得到的普遍门槛为 **$2/N$**，故 357 首段的 $1/b$ 可一律换成 $2/b$。以下先在一个给定参数 $s_*$ 的标记上证明外幂下界。

## 一　重数不能让一枚非紧作用完全落在单一档

在 $M_\sigma=U_\sigma\otimes W_\sigma$ 内，选取 $K$ 不变的乘积度量表示原 Hermitian 度量，因不可约及 Schur 可做到。写 $J$ 为圆权算子，在 $V^{p+j,p-j}$ 上为 $j$。它自伴随，并正规化 $1\otimes\operatorname{End}(W_\sigma)$ 的李代数，故
$$
           J|_{M_\sigma}=X_\sigma\otimes1+1\otimes Y_\sigma
\tag{1}
$$
其中 $X_\sigma,Y_\sigma$ 均可取自伴随。直接把 $J$ 按 $U_\sigma$ 的一组正交基写成方阵块，与 $1\otimes A$ 作交换子；每一非对角块和任何两份对角之差都与任意 $A$ 交换，故为纯量。取其中一份对角为 $Y_\sigma$ 即得。

设 $\lambda_i$ 为 $X_\sigma$ 的 $d$ 枚特征值，$\mu_j$ 为 $Y_\sigma$ 的 $a$ 枚特征值，令
$$
        \beta_\sigma=\min_j\frac1d\sum_i|\lambda_i+\mu_j|,
          \qquad
        \beta=\frac1{[F:\mathbf Q]}\sum_\sigma\beta_\sigma .
$$
$\lambda_i+\mu_j$ 全为整数。对角分解只准在两项间移动同一个实常数，故 $\beta_\sigma$ 无歧义，且 $\beta_{\bar\sigma}=\beta_\sigma$，因为复共轭反转圆权。

至少有一枚 $\sigma$ 使 $X_\sigma$ 非标量。否则每个 $G$ 元都保持 $s_*$ 的所有霍奇档，实单值在本块上既保极化又保 Weil 算子，因而酉。但本块有不变整格，所以单值有限。闭包连通，这便与非平凡块矛盾。

只要 $X_\sigma$ 非标量，就有 $\beta_\sigma\ge1/d$。若有两枚这样的嵌入或 $a\ge2$，已得 $N\beta\ge2$。若恰一枚且 $a=1$，这一枚必是实嵌入，故其整数圆权正负对称，非恒定时绝对和至少二。综上
$$
                                 \beta\ge2/N .
\tag{2}
$$

## 二　逐档减去不同的均值

在 $M_{\sigma,j}(s)=M_\sigma\cap V^{p+j,p-j}_s$ 上给修正权
$$
                             w_{\sigma,j}=|j|-\beta_\sigma .
$$
令 $A_*$ 在各档按修正权作用。则对 $K$ 的 Haar 概率，
$$
                  \int_K g^{-1} A_* g\,dg\ \ge\ 0 .
\tag{3}
$$
在 (1) 的 $Y_\sigma$ 特征基上，每个 $U_\sigma$ 副本都被 $A_*$ 保持。其平均为标量，按迹即 $\frac1d\sum_i|\lambda_i+\mu_j|-\beta_\sigma\ge0$。故 (3) 成立。

取任意 $l$ 维复子空间 $L\subset M_\mathbf C$。如 [352](./sum-pole-weight.md) 的单位楔计算，(3) 保证有 $g\in K$，使 $gL$ 的 Plücker 向量在修正权总和非负的某个分量上非零。这个断言只涉及 $s_*$ 的固定档。按 $K$ 稠密及真实单值在 $G_\mathbf C$ 中稠密，可取这样的 $g$ 直接来自单值，因为非零为正则开条件。

在万有盖上，各个档的投影 $P_{\sigma,j}(s)$ 都实解析，因为霍奇分解由全纯滤过与其共轭取恒秩交给出。外幂再按各 $(\sigma,j)$ 所选份数分直和，各组合的投影也是实解析。若 $\bigwedge^l L$ 在某一固定非空参数开部的全部非负修正权分量均为零，沿万有盖解析延拓即处处为零。取 $s_*$ 的所有单值提升，便与刚才的结论矛盾。这里仅移动同一标记的参数，不用周期像在某个对称空间内有实内点。

因此对每个相对紧开球 $B$，按单位可分解楔的紧性，同 352 有
$$
    \sup_{s\in B}
       \left\|\left(\sum_{\sigma,j} R^{|j|-\beta_\sigma}
                      P_{\sigma,j}(s)\right)^{\wedge l}\xi\right\|
                         \ge c_B\|\xi\|\qquad(R\ge1)
\tag{4}
$$
对每个实可分解 $\xi$。因为取所有非负总权分量的范数之最大再于 $B$ 求上确界，给出单位楔紧集上的正连续函数；各分量投影于闭球有共同上界。这里各个 $\beta_\sigma$ 固定取自参考点 $s_*$。

## 三　不把不同嵌入误作独立的整格

取 $M$ 内所需满格，放大为包含它的 $\mathcal O_F$ 模格 $\Lambda$；取其与整数环乘积的整包即可，因为用一份固定有限整基只引进有界分母。由 [Dirichlet 单位定理](https://math.mit.edu/classes/18.785/2015fa/LectureNotes14.pdf#page=6)，每个 $R\ge1$ 有一个 $\eta_R\in\mathcal O_F^\times$ 使
$$
               \log|\sigma(\eta_R)|
                      =(\beta-\beta_\sigma)\log R+O(1)
$$
对全部嵌入同时成立。右侧主项共轭相同，按实位一次、复位两次求和为零，故在单位对数满格的一份有界基本域内取差即可。

写 $D_{s,R}$ 在原档上乘 $R^{|j|}$，则
$$
                 R^{-\beta}D_{s,R}\eta_R
$$
相对于 (4) 中的算子只多左乘一份有界可逆矩阵，逆也一致有界；在每个 $M_\sigma$ 上仅乘一个模长上下有界的复数。又 $\eta_R\Lambda=\Lambda$，故这种改变并不更改原格的最短向量问题。由此避免误把各 $\Lambda$ 的单个复投影当作离散格。
