# 614　逐内球作同一个 Schubert 交，再取全局极限

用 [第 613 页](./613-pole-extend.zh.md) 的截面矩阵 $S_m$。缩至 $U_{R_m}$，它处处给一份满射
$$
                      \mathbf C^a\longrightarrow (G_m)_z,\qquad
                                 \operatorname{rank}G_m=r.
$$
$a$ 可随 $m$ 增长，$r$ 固定。必要时补零列，使 $a>r$。取随机的复 $r-l+1$ 平面 $W\subset\mathbf C^a$，在 $U_{R_m}$ 取 $W$ 的像秩小于 $r-l+1$ 的退化循环 $Z_m$。

## 一　平均及与列数无关的常数

令 $f$ 为这份满射给出的到秩 $r$ 商 Grassmann 簇的全纯映射，记 $Q$ 为通用商，带商度量。几乎所有 $W$ 都给纯余维 $l$ 的有效整解析循环，允许空，类为 $c_l(G_m)$。平均积分流等于
$$
                             f^* c_l(Q)
$$
右边取 Chern–Weil 形式。以下核实这一用法。

在 Grassmann 簇上条件就是 $\ker q\cap W\ne0$ 的特殊 Schubert 簇。用 $\mathbf P(W)$ 中的一条核线作关联解消。这是在积上使 $Q\otimes\mathcal O(1)$ 的一枚截面为零，处处横截，因为可改商的微分在给定核线上取任意值。按顶陈类积分消去 $\mathbf P(W)$ 给 $c_l(Q)$。一般酉平移对 $f$ 横截于各秩层，过较深层者不贡献顶维，因核交维数 $d$ 的层余维为 $d(l-1+d)$，即使另计 $\mathbf P^{d-1}$ 仍足。退化集在深层附近是相应矩形秩簇乘光滑因子，由横截在非零主子式处作 Schur 消去即见。故关联推前给所称纯循环。酉平移取 Haar 概率，由 Sard 和 Fubini 在光滑关联上积分，等于先平均 Schubert 流再拉回。具体可在关联解消乘酉群上用评价到 Grassmann 簇的满秩映射作纤维积分，其与沿 $f$ 的光滑换底交换。积分均先测紧支，故也用于非紧球。平均流是酉不变光滑形式，与 $c_l(Q)$ 同类，故相等。理由是若两者差有原像，平均原像仍为原像，但奇次不变形式皆零，基点稳定子含在切空间作用为 $-1$ 的元素。

记 $\omega_G=c_1(Q)$ 为 Plücker 形式。取任意 $l$ 维复切平面并在其上以 $\omega_G$ 规范标架，$c_l(Q)$ 限制的绝对值至多 $C_{r,l}\omega_G^l$。确实在单位正交分解下，切向量是从核到商的矩阵，度量为固定倍的 Hilbert–Schmidt 范数平方；商曲率在两枚切向量 $A,B$ 上由 $AB^\dagger$ 给出，逐项有界。可用图坐标中商度量矩阵 $(I+AA^\dagger)^{-1}$ 在零点求导核实。故常数不会随着 $a$ 增大。

## 二　由全部极大子式计算势

给 $j_0\le j\le m$。在 $U_{R_j}$ 取 $A=T_{j,m}^{-1} S_m$，看成固定行数的环境矩阵。第 613 页 (2) 给
$$
            \phi=\log\|\Lambda^r A\|^2,\qquad |\phi|\le C H_j.
$$
范数平方为全部 $r$ 阶子式模平方和。$\Lambda^r A$ 在每点秩一，其射影类是商端行列式的对偶类及像端行列式线的 Segre 积，前者正是定义 $f$ 的 Plücker 线，后者用环境坐标。故
$$
                      0\le f^\ast\omega_G
                         \le \mathrm i\partial\bar\partial\phi/(2\pi).
$$
用 [第 585 页](./585-pole-price.zh.md) 同一缩放盒积分。令 $k=N-l>0$，则
$$
            \mathbf E\,\operatorname{Vol}(Z_m\cap U_{R_j/2})
                      \le C R_j^{2k} H_j^l.                                \tag{1}
$$
确实在 $\rho\asymp u$ 的每个缩放盒，缩小后由上一节的切平面估计及 $l$ 次分部积分，上界为 $C u^{2k} H_j^l$，汇总二进层因 $k>0$ 得 (1)。这也说明只需 $U_{R_j}$ 上的势上界和下界，不用指定一个对全体 $j$ 共同有界的环境矩阵。在本解释中 $\Lambda^r A$ 的两条线都由非零全纯矩阵按射影取向，不曾要求全局选取其分解向量。

用 Markov 及 $\sum_{j\ge1} j^{-2}<\infty$，取一份实际 $Z_m$，对 $j_0\le j\le m$ 同时有
$$
                  \operatorname{Vol}(Z_m\cap U_{R_j/2})
                         \le C' j^2 R_j^{2k} H_j^l .                         \tag{2}
$$

## 三　一次极限

由 (2)，每一固定紧部上的整流质量有统一界，且从某处起在该紧部附近均无边界。由 [Federer–Fleming 紧性，参见 De Lellis 定理 2.10](https://www.math.ias.edu/delellis/sites/math.ias.edu.delellis/files/survey_CDM_24.pdf#page=7) 的局部版本及对角子列，得到局部整流极限 $Z$。也可在一列固定较大紧部先切片，按余面积逐项选边界质量有界的半径再限制至内紧部。极限仍为正、闭、纯双维 $(k,k)$，按 [King 定理，参见 Harvey–Shiffman 引言](https://math.jhu.edu/~shiffman/publications/10%20holomorphic%20chains%201974.pdf#page=2) 即有效整解析循环。紧支闭形式测试给它在 $U$ 上的类是 $|D|(l-1)!w|_U$，因为第 612 页的各丛都有这个固定陈类，且极限前的一切足够大球已包含每份测试支撑。质量下半连续给出 (2) 对极限仍成立。

最后 $R_j=L^j$ 相邻比固定，在所需半径的上一档用 (2)，代回第 612 页的 $H_j$，将 $j^2$ 吸收到 $\exp(C(1+\log\log R)^2)$。即证 [第 609 页](./609-pole-global.zh.md) (2)。
