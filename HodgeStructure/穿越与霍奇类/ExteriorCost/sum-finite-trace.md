# 带任意字符的分拆，求和纤维的中次秩只用行长两两之差

按 [289](./sum-finite-boxes.md)。若有首行超过 $s_i$，相应幂等已为零。否则令 $\mu_i=\lambda_i^{\mathrm t}$，补零至 $s_i$ 行。记 $f^\mu$ 为 Specht 模维数，$D_\mu(s)=\dim\mathbf S_\mu\mathbf C^s$ 为普通 Schur 函子维数，并置
$$
       R_s(\mu)=\frac{\displaystyle\sum_{1\le a<b\le s}
                 (\mu_a-\mu_b)(s+\mu_a-\mu_b)}
                         {s(s^2-1)}.
$$
则 $F_t$ 上 $P_\lambda$ 的像只在中次 $k-1$，且该次维数恰为
$$
    \boxed{\quad \left(\prod_i f^{\mu_i}D_{\mu_i}(s_i)\right)
                                     \sum_i R_{s_i}(\mu_i).\quad}
\tag{1}
$$
各 $s_i\ge2$。每个 $R$ 非负，且为零恰当各 $\mu$ 的补零后行长全相同。因此只有每组均为 289 的指定矩形时才为零。

## 一　全部有效字符集中于中次

先把每张盖按 $\ker\chi_i$ 取商。光滑性仍成立，因为各新的分歧值是原分歧值的子集。按适当换底或有限群不变量，所求 Betti 位置不变。此后每份是循环盖上的忠实字符，有效分歧表恰为实际分歧表。

删掉任一坐标落在本张分歧点上方之处，得光滑仿射开部，因它是若干仿射曲线之积中求和取值 $t$ 的闭集。所删边界的相应字符部分为零：选首个落在分歧上的位置，再按分歧值分层，其非平凡惯性群逐点固定。由开闭和对偶，在此字符位置完整上同调等于开部紧支撑及普通上同调。光滑仿射的维数界及对偶使二者只能在 $k-1$ 次相遇。

## 二　逐枚置换的迹

对 $\sigma=(\sigma_i)\in\prod_i\mathfrak S_{k_i}$，每一组有 $c_i$ 个循环，长度记为 $l_{ij}$，$c=\sum c_i$。在已取全部字符的中次上，
$$
       \operatorname{tr}(\sigma)=
             \left(\prod_i\operatorname{sgn}(\sigma_i)s_i^{c_i}\right)
                                \sum_{i,j}\frac{l_{ij}^2}{s_i}.
\tag{2}
$$

核对。沿有限投影到 $E^k$ 的求和纤维，取每槽的字符部分。每张系数在分歧点茎为零，在其它点为一维。置换固定点处同组各循环内部只取同一份线的张量幂，交换在其上恒等（此时各茎均在零次）。由有限置换的等变欧拉特征，超迹就是
$$
       \int_{\sum l_{ij}x_{ij}=t}
                         \prod_{i,j}(1-1_{\Sigma_i}(x_{ij}))\,d\chi .
$$
也可先在整盖上用换层乘置换的固定点公式，再做字符平均，得到相同茎迹。

展开后若留两枚以上自由坐标，余纤维是正维阿贝尔簇的有限批平移，欧拉特征为零。没有自由坐标则违反 $t$ 正则。仅余一枚时，乘 $l_{ij}$ 的映射给 $l_{ij}^2$ 个点，其余每个固定坐标有对应的 $s$ 种取法，带号 $(-1)^{c-1}$。乘中次符号 $(-1)^{k-1}$ 即为 (2)。

## 三　只需一次拆圈、合圈

对每一组分别算，省掉组指标。因迹中已有置换符号，取 $\lambda$ 中心投影相当于改用 $\mu$ 的字符 $\chi^\mu$。在 $\mathfrak S_n$ 上，$n=k_i$，设
$$
 \begin{aligned}
   B&=\frac1{n!}\sum_\sigma\chi^\mu(\sigma)s^{c(\sigma)}
                                     =D_\mu(s),\\
   A&=\frac1{n!}\sum_\sigma\chi^\mu(\sigma)s^{c(\sigma)}a(\sigma),
 \end{aligned}
$$
$a(\sigma)$ 数在同一循环内的无序不同位置对。第一个等式由 [Schur–Weyl 对偶](https://ocw.mit.edu/courses/18-755-lie-groups-and-lie-algebras-ii-spring-2024/mit18_755_s24_lec_full.pdf#page=150)，因张量幂上的置换迹为 $s^{c(\sigma)}$。

全部换位之和在 $\mu$ 上按标量
$$
                    C_\mu=\tfrac12\sum_j\mu_j(\mu_j+1-2j)
$$
作用，本页约定一行给正号。直接看 $\mathfrak{gl}_s$ 的 $\sum E_{ij}E_{ji}$：在张量幂是 $ns$ 加两倍全部换位之和，在 $\mu$ 的最高权向量上是 $\sum\mu_i^2+\sum_{i<j}(\mu_i-\mu_j)$，故得此式。

将这一次换位从字符搬到 $s^{c(\sigma)}$ 上。同圈拆开添一圈，不同圈合并少一圈，故
$$
        C_\mu B=\frac{\binom n2}{s}B+(s-s^{-1})A.
$$
而各圈长度的平方和是 $n+2a(\sigma)$。因此 (2) 中本组多出的这一项给
$$
       (nB+2A)/s=
       B\,\frac{n s^2+2s C_\mu-n^2}{s(s^2-1)}=B R_s(\mu).
$$
末步只用了 $\sum_{i<j}(\mu_i-\mu_j)^2=s\sum\mu_i^2-n^2$ 及 $\sum\mu_i=n$。每次其余组用 $B$，最后补回各中心幂等的 $f^{\lambda_i}=f^{\mu_i}$，即 (1)。
