# 在有序点组中造一张不可约且全对称的支撑

设 $S,d,H$ 如 [642](./642-slope-finite.zh.md)，$1\le p<d$，$r\ge2$ 固定。给定 $\alpha\in\mathrm{CH}^p(S)_{\mathbf Q}$。可以在 $S^r$ 中取一张不可约约化、置换不变的余维 $p$ 子簇 $Z$，满足
$$
             [Z]=A H_r^p+B\sum_{i=1}^r\alpha_i,\qquad
             H_r=\sum_i h_i,\qquad B\in\mathbf Q^\times ,
                                                                    \tag{1}
$$
其中 $\alpha_i,h_i$ 由相应位置拉回。能使 $A>0$ 任意大而 $B$ 固定。特别可使 $Z$ 向任意 $r-1$ 个位置的投影均支配，也必遇到有序相异点开部。

## 一　有序与无序同时控制

写 $X=\operatorname{Sym}^r S$，在相异位置上写 $X^o$，对应有序开部 $U\subset S^r$。在平展商 $U\to X^o$ 上，$\sum_i\alpha_i$ 下降为一枚有理 Chow 类，推前后除以 $r!$ 即可。取射影解消 $P\to X$，在 $X^o$ 上不变。把该类通过闭包提升为 $\beta\in\mathrm{CH}^p(P)_{\mathbf Q}$。再取 $P$ 在 $U$ 的函数域内的正规化并解消，得到光滑射影整簇 $P'$ 及泛有限满射 $u:P'\to P$。在 $X^o$ 以上用原有的有序开部 $U$。

在 $P$ 上能取很丰沛 $J$，使 $u^*c_1(J)|_U=mH_r|_U$，$m>0$。事实上在 $X$ 上先用 $H$ 嵌入给出的线性式乘积映射，唯一分解说明纤维有限，所拉一次丛丰沛，向 $S^r$ 拉回为外积 $H^{\boxtimes r}$。解消可取为仅在补集上逐次吹起。在每次吹起时用上一层很丰沛丛的充分高幂及负例外扭转，取得所需的 $J$。

## 二　一份一般截面在有序侧仍然不可约

按主册 1789 第一节在 $P$ 上用 $\beta$ 取固定秩 $l\ge p$ 的丛 $F$，使充分大的 $t$ 上有
$$
     c_p(F\otimes J^t)=A_t\, c_1(J)^p+B\beta ,
          \qquad  A_t\longrightarrow+\infty,\qquad B\ne0 .
$$
这里只用 $\beta$ 的实际循环表达，允许先清分母。$\beta=0$ 时亦可按此式取纯扭转丛。

在 $P\times\mathbf P^{l-p}$ 上取 $(F\otimes J^t)\boxtimes\mathcal O(1)$ 的一般截面，考察其沿 $u\times1$ 的拉回。所用截面空间在 $P'\times\mathbf P^{l-p}$ 上仍整体生成，故零集光滑且预期维数 $rd-p$，并且在边界上的维数至多 $rd-p-1$。沿辅助射影位置推前顶陈类是 $u^*c_p(F\otimes J^t)$，非零由和 $u^*c_1(J)^{rd-p}$ 的交数首项看出。

连通性不能只说极化拉回仍丰沛。这里用 [Grauert–Riemenschneider 消没；泛有限形式见 Lazarsfeld 定理 4.1.5 后的说明](https://www.math.stonybrook.edu/~roblaz/LSGAV.Prelim.Draft.pdf#page=102)，即 $R^i u_*\omega_{P'}=0$ 对 $i>0$ 成立。也可先作相应的 Stein 分解，再用双有理版本和有限推前。故对固定丛 $F$ 和每个 $1\le j\le l$，投影公式、Leray 与 Serre 消没给出
$$
    H^i(P',\omega_{P'}\otimes u^*(\wedge^j F\otimes J^{tj}))=0
                                \qquad(i>0,\ t\gg0).
$$
由 Serre 对偶，Koszul 解消的负次数第 $j$ 项只可能在总上同调次数 $rd+l-p$ 非零，辅助射影空间一侧用了 $\mathcal O(-j)$。这个数严格大于 $l$，故零集的整体函数只有常数。光滑连通给出不可约。

向 $P'$ 投影的像恰为一张不可约子簇，推前非零使它维数为 $rd-p$，每个非空几何纤维是线性空间，故泛度一。相异开部内的像由无序侧的条件定义，因而保持全对称。回到 $U$ 再在 $S^r$ 取闭包，得到所求 $Z$。由于所有两位置相等的对角线余维 $d>p$，从 $S^r$ 到 $U$ 的余维 $p$ Chow 限制为同构，遂有 (1)，其中 $A=m^p A_t$。

最后，如向除去第 $i$ 位的投影不支配，则
$$
                \int_Z h_i^{d-p}\prod_{j\ne i}h_j^d =0.
$$
但代入 (1) 的 $A$ 项得到严格正的首项，余项不变，故 $t$ 充分大时全部这些投影支配。
