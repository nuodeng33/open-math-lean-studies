# 随半径重求的余体积凸包。各次极小都只有对数幂误差

为去掉 [385](./pole-equalize.md) 的单值不可约限制，先作一项实解析论证。对照 [Breuillard–de Saxcé，《A subspace theorem for manifolds》](https://ems.press/content/serial-article-files/48218#page=6) 的斜率与 Harder–Narasimhan 过滤，特别是该文第 4283–4284 页的非发散估计及第 4289–4290 页的多阶讨论。这里允许凸包随 $R$ 变化，只求各个实际尺度上的误差界。证明只用第一极小的定量非发散估计，在每个所需顶点明写商格上的新矩阵。后页将把几何上的凸包限制到单值子模。

## 一　记号

在连通实解析坐标开部，取一批可逆 $b$ 阶实矩阵 $F_R(s)$，$R\ge2$。要求其全部坐标在同一份固定的有限维实解析函数空间中。设每个 $F_R$ 为连续矩阵族（关于 $s$），没有对 $R$ 的连续性要求。固定一份整格 $\Lambda$。取闭包紧的足够小开球 $U$，用 [359](./sum-pole-monodromy.md) 第一节的一致 good 估计。以下先取二进半径 $R$。

对任意有理子空间 $L$，用 $\Lambda\cap L$ 的整基外积为 $\xi_L$，记
$$
       f_s(L)=\|\Lambda^{\dim L}F_R(s)\,\xi_L\|,\quad
       f(L)=\sup_{s\in U} f_s(L),\qquad c(L)=\log f(L).
$$
$\Lambda^j F$ 在这里表 $F$ 的第 $j$ 外幂。零空间余体积一。各秩上的最小 $c(L)$ 都达到，因为可在一个固定点用 $F_R(s)$ 的可逆性控制整外积的长度。取全部 $(\dim L,c(L))$ 的下凸包折线 $P$，令 $\sigma_i=P(i)-P(i-1)$。

**工作引理。** 对几乎每个 $s\in U$，在所有充分大的二进半径，同时有
$$
       \left|\log\lambda_i(F_R(s)\Lambda)-\sigma_i\right|
                                   \le C_s\log(2+\log R),
             \qquad 1\le i\le b .
\tag{1}
$$
若同一二进层内 $F_R(s)$ 所给各向量范数一致可比，结论对所有大半径成立。因为这时各 $c(L)$ 只变 $O(1)$，故凸包值及斜率同样如此。

会用下面的同时取值性质。对固定有限维实解析函数空间中的至多固定个数的向量值函数，可在 $U$ 同时达到各自上确界的固定正比例。把非零者按上确界归一，若无统一比例，则取一列坏例及同收敛子列，得到数个非零实解析函数组，零集并覆盖 $U$，矛盾。此论证允许由原空间的分量乘有限次所得的新空间。

## 二　单个顶点

取任一顶点 $0\le j<b$，选 $L$ 实现 $c(L)=P(j)$。不需要对不同顶点预选嵌套空间。固定 $\Lambda/(\Lambda\cap L)$ 的任一整基。定义从此商格的实空间到 $\bigwedge^{j+1}\mathbf R^b$ 的线性单射
$$
      T_s(\bar x)
        =\frac{(\Lambda^j F_R(s))\xi_L\wedge F_R(s)x}{f(L)} .
$$
这是先把 $F_R(s)x$ 正交投到 $F_R(s)L$ 的垂面，再乘 $f_s(L)/f(L)$ 并作等距嵌入。所以它的长度不大于原向量像的长度。

给商格一个秩 $k$ 本原子群，令 $L'\supset L$ 为其原像所张的有理子空间。以 $\eta$ 表该子群的整基外积。由体积的正交分块，
$$
      \|\Lambda^k T_s\,\eta\|=
       \frac{f_s(L')\, f_s(L)^{k-1}}{f(L)^k}.
$$
用第一节的同时取值，得
$$
       \sup_{s\in U}\|\Lambda^k T_s\,\eta\|
        \gg \exp\big(c(L')-c(L)\big)
        \ \ge\ \exp\big(k\sigma_{j+1}\big).
\tag{2}
$$
任意非本原子群只增加一枚正整数倍率。

## 三　保持体积的方阵替代

相对于商格所选基，用正定方阵
$$
                    e^{-\sigma_{j+1}}\,(T_s^\mathsf t T_s)^{1/2}
$$
作用于 $\mathbf Z^{b-j}$。它与 $e^{-\sigma_{j+1}}T_s$ 对一切向量和所有阶楔给出相同的 Euclidean 长度。虽平方根的矩阵元未必属于固定解析空间，各阶楔范数均由 $T_s$ 计算，故仍有共同的 good 常数。具体每个楔像都由至多 $b^2$ 枚原坐标函数的乘积作线性组合，仅常系数含 $R$、$L$、商格基及子群。对其全部坐标选取上确界最大的一项即可。改用坐标最大范数只损失维数常数，包括在方阵上。可把起始球取成放大 $3^b$ 后仍适用共同 good 估计的球。

由 (2)，按 [Kleinbock–Margulis 定理 5.2](https://arxiv.org/pdf/math/9810036#page=14) 可对全部选择共用一个正常数 $\rho\le1/b$。取 $\epsilon=(1+\log R)^{-C}$ 令 $C$ 充分大，每个顶点的坏集测度至多 $O((1+\log R)^{-2})$。每个 $R$ 只选一套顶点代表，数目至多 $b$。故用 Borel–Cantelli，几乎每个参数对所有充分大的二进 $R$，在每个上述顶点都有
$$
              \|F_R(s)x\|\ge\|T_s(\bar x)\|
                   \ge (1+\log R)^{-C}e^{\sigma_{j+1}}
                          \quad (x\in\Lambda\setminus L).
\tag{3}
$$

给定 $i$，取其所在那段的左顶点 $j<i$。因 $\sigma_{j+1}=\sigma_i$，且任意 $i$ 个无关格元中至少一个不在 $L$，(3) 给出 (1) 的下界。上界用 [380](./pole-integer-lift.md) 的整基及
$$
       \prod_i\lambda_i(F_R(s)\Lambda)
        \le C_b f_s(\Lambda_\mathbf Q)
        \le C_b e^{P(b)}=C_b\prod_i e^{\sigma_i}.
$$
每次除以另外 $b-1$ 份已得下界即可。

以上不需要矩阵族的 Zariski 闭包在代数数域上有定义，也不声称斜率除以 $\log R$ 后有极限。半径之间没有额外标记选择。
