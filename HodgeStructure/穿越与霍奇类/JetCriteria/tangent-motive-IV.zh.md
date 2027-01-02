# 二次切面整分拆四　补投影的整 Betti 实现就是交上同调

取[第一份](./tangent-motive-I.zh.md)的假设和投影。$\Delta$ 的复奇异层 $Z$ 余维 $2r+1$，横向为仿射二次锥。记 $\pi:\widetilde\Delta\to\Delta,\ i:Z\to\Delta,\ j_0:\Delta-Z\to\Delta$。一律按在光滑开部常层次数为零的约定取中间交复形
$$
         \mathcal I_\Delta=\tau_{\le2r}Rj_{0*}\mathbf Z,\qquad
         IH^a(\Delta,\mathbf Z)=\mathbb H^a(\Delta,\mathcal I_\Delta).
$$
这是[Deligne 截断构造](https://arxiv.org/pdf/2105.12045#page=56)在实余维 $4r+2$、单一奇异层时的具体式。

有整同构
$$
             H^*(P_\Delta,\mathbf Z)\simeq IH^*(\Delta,\mathbf Z).
$$
以下给出推导，不对整数系数引用分解定理。

## 一　两个分量之间的映射

置 $K=R\pi_*\mathbf Z$。按第一份 $a_i$、$F=Z\times Q_v$，取
$$
      T=\bigoplus_{b=0}^{2r-1}i_*\mathbf Z_Z[-2b-2]
                \xrightarrow{\ U\ } K
                \xrightarrow{\ R\ }T .
$$
为避免下标冲突，本页用 $b$ 给分量编号。$U$ 由拉到 $F$、乘 $a_b$ 后沿光滑例外闭嵌入施 Gysin 得到。$R$ 用限至 $F$、乘 $-a_{2r-1-b}$ 及沿 $Q_v$ 积分给出。均为 $\Delta$ 上自然的导出范畴箭头。

在任一 $Z$ 的点取茎，$K$ 的上同调为 $H^*(Q_v,\mathbf Z)$，$U$ 的第 $b$ 个值为 $-h a_b$。这是先在 $F$ 上用自交给 $\ell-h$，再限制到纤维的结果。故 $RU$ 在各茎上诱导恒等，特别它在导出范畴内可逆。于是有分拆三角
$$
                 T\xrightarrow{U} K\longrightarrow K'
                                        \longrightarrow T[1].
$$
取上同调时 $K'$ 对应第一份幂等 $1-U(RU)^{-1}R$ 的像，亦可直接与 $\ker R$ 比较。

## 二　识别剩余部分

$K'$ 在开部就是常层。由例外上的整基 $h a_b,1,\lambda_+$，每个奇异点的茎只有零次和 $2r$ 次两份整数；正次那份由 $\lambda_+$ 模超平面项给出。开部限制给自然映射 $K'\to Rj_{0*}\mathbf Z$，因为 $K'$ 在普通茎上没有高于 $2r$ 的上同调，它通过 $\mathcal I_\Delta$。

在横向锥的穿孔邻域，映射在上同调上就是 $Q_v$ 到其 $\mathcal O(-1)$ 圆丛的拉回。严格地说，$K\to K'\to Rj_{0*}\mathbf Z$ 在开部是恒等，故由开嵌入伴随它就是原来的限制。由圆丛的 Gysin 正合列，至 $2r$ 次为止，圆丛只有零次与 $2r$ 次的上同调；后者为
$$
                     H^{2r}(Q_v,\mathbf Z)/\mathbf Z h^r.
$$
拉回从 $K'$ 的这两份上同调逐项整同构，故 $K'\simeq\mathcal I_\Delta$，证毕。这里的正次整生成元应取一份平面，两族之差在商中是两倍。

由第三份动机分拆，这给出
$$
    H^m(D,\mathbf Z)\simeq
         \bigoplus_{a=0}^{2r-1} H^{m-2a}(X,\mathbf Z)
                      \oplus IH^{m-2r}(\Delta,\mathbf Z).
$$
在有理系数上，补投影从光滑射影的 $\widetilde\Delta$ 赋予其实现纯霍奇结构，按展开式各补相应 Tate 扭转。这里只需上述普通拓扑的整比较，不把任一额外整分拆定理当作输入。
