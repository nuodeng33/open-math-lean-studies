# 566　一个固定参数空间上，全部陈形式逐点保型

接同组 moving-curve-VI–X。那组给出的反全纯导数阶为 $k^{-1/2}$，无迹联络可以一致收敛。本组在这一阶作**逐点精确校正**，保留给定联络本身。以下为手证。

取光滑连通复射影 $X$，$\dim_\mathbf C X=n\ge2$，固定很丰沛线丛 $L$ 和一份射影嵌入的度量。对每个 $r\ge2n$、充分大的固定 $b$ 置
$$
        F_b=\big(H^0(X,L^b)^\vee\big)^{\oplus(r-n+2)},\qquad
         G=\operatorname{Gr}_{\rm quot}(r,F_b).
$$
固定 $F_b$ 的 Hermitian 内积，$Q$ 为万有商。用下文的开部 $U\subset G$，每个点都给出 $X$ 上一条整代数曲线。

**工作定理一。** 对 $X$ 上任意光滑 Hermitian 秩 $r$ 丛 $V$ 和任一光滑酉联络 $D$，每个充分大整数 $k$ 都有光滑嵌入 $\phi_k:X\to U$，且有**酉丛同构**
$$
             (\phi_k^*Q,\phi_k^*\nabla^Q)
                      \simeq (V,D)\otimes (L^k,\nabla_k).              \tag{1}
$$
其中 $\nabla_k$ 是 $L^k$ 上由固定数目全纯截面给出的商度量的 Chern 联络，与 $V,D$ 无关。其曲率按 $\mathrm i/(2\pi)$ 正规化为 $\omega_k$，满足 $c k\omega_X\le\omega_k\le C k\omega_X$。在固定度量下
$$
       c'\sqrt k\,|v|\le |d\phi_k(v)|\le C'\sqrt k\,|v|,\qquad
                    \|\bar\partial\phi_k\|_\infty\le C' k^{-1/2}.       \tag{2}
$$
开部、列数及 $b$ 只依赖 $X,L,r$，可先于 $V,D$ 选择。起始的 $k$ 和 (2) 常数可依赖 $V,D$。

**工作定理二。** 有仅依赖 $n$ 的固定 $r$，使任给 $1\le p<n$ 与有理 $\alpha\in H^{2p}(X,\mathbf Q)$、任给其光滑实闭形式代表 $\beta$，有 (1)、(2) 的实例满足
$$
             \boxed{\quad
             \operatorname{ch}(\phi_k^*\nabla^Q)
                                = e^{\omega_k}(r+a\beta)
                    \quad\text{逐点等式}\quad}                          \tag{3}
$$
其中 $a>0$ 为固定整数。还可同时给多个不同次数的 $\beta$，取共同 $a$。若 $\alpha$ 为霍奇类，取 $\beta$ 为谐和代表，则每阶陈形式均为纯 $(j,j)$ 型，所有无迹曲率在酉识别下是同一份固定光滑形式。$p\ge2$ 时拉回 Grassmannian 的 Plücker 形式恰为 $r\omega_k$，且
$$
                            \zeta_p(\phi_k^*\nabla^Q)=a\beta .
$$
在 Grassmannian 上取的任一标准不变度量的谐和形式，都被逐点拉到相同双次数的闭形式。第 570 页说明这一点和它与代数性的距离。

## 一　保留整曲线的开部

对照 moving-curve-I、II、VI。用 $r$ 行、$r-n+2$ 列的 $L^b$ 矩阵，取极大子式定义秩亏概形。首亏一层的余维仍为 $n-1$，亏二层起的余维仍至少 $2n$。所以第一份第一节的有限喷射迭代逐字保留，临界秩的一阶坏值仍需 $n+1$ 个条件。依次在 $n+1$ 个不同点上要求奇异，扣去这些点的维数后仍有余维至少 $n+1$。排去这批坏表及其闭包，在系数满秩开部取换标架商，得 $G$ 的开部 $U$，余集复余维至少 $n+1$。

Eagon–Northcott 仍长 $n-1$，全为高负扭，末项对偶后为一批 $\omega_X\otimes L^{br}$。故由该组第二份的 Jacobian 包含及短概形分离，得到每份曲线均整。此处先固定 $r$ 后增大 $b$，允许短概形的统一长度依赖 $r$。同组第六份 (1)、(2) 仍适用，$X\times U$ 上的实际曲线族类为
$$
                  c_{n-1}(L^b\boxtimes Q).
$$
于是 $\phi_k$ 携带的是同一参数空间中真整曲线族的逐点参数，且每份 $c_p(\phi_k^*Q)$ 可由曲线类沿第一端乘 $L^{p+1}$ 后推前读出非零倍。拉回在 $2n$ 次以下及端点保霍奇型只须普通陈类保型，因为补的余维至少 $n+1$。不将光滑参数映射本身当成代数态射。
