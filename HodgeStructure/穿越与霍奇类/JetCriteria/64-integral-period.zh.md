# 不知子簇的方程仍能读出行列式分量的整性

接[第 62 份](./62-cyclic-model.zh.md)，取很一般支点。设 $W\subset C^{2p}$ 为任意不可约约化 $p$ 维子簇，对 $\mathcal D$ 的投影非零。令
$$
    M=H^1(C,\mathbb Q),\quad K=\mathbb Q(\zeta),\qquad
    T_W(u_1,\ldots,u_{2p})=\int_W\prod_i\operatorname{pr}_i^*u_i .
$$
保留显示的因子次序。当 $u_i$ 均为整类时，$T_W$ 取整数。用 Poincaré 对偶识别一维同调与一次上同调，记 $\sigma$ 为甲板变换的推前，故上同调用逆拉回。由 $\zeta\mapsto\sigma$，$M$ 成为 $2p$ 维 $K$ 空间。

## 1　整向量和一个测试变换

令 $Q$ 为曲线杯积配对，记
$$
       H(v,w)=\sum_{i=0}^{l-1}Q(v,\sigma^i w)\zeta^i.
$$
这是第一变量 $K$ 线性的斜 Hermite 型，且 $\operatorname{Tr}_{K/\mathbb Q} H=lQ$，因为 $\sum_i\sigma^i=0$。

存在 $2p$ 个整类 $v_1,\ldots,v_{2p}$，组成 $K$ 基，$H$ 的矩阵为 $p$ 份正交直和
$$
             \begin{pmatrix}
              0&1-\zeta\\ \zeta^{-1}(1-\zeta)&0
             \end{pmatrix}.                                      \tag{1}
$$
并不要求这组向量生成每个整点。

给出构造。底球面内取只含三个支点、局部指数依次为 $+1,-1,+1$ 的闭盘。边界提升连通，因为总指数为一。逆像盘面 Euler 数为 $l-3(l-1)=3-2l$，一条边界，亏格 $l-1$。沿这条分离圈切割，一次同调作正交直和。将补面用一份带单个正支点的分歧盘补回，就得到同型、少一对支点的覆盖。补盘不改变一次同调，操作在甲板作用下相容。重复 $p$ 次后只剩两点覆盖，其一次同调为零。

在每个三点盘内取两条简单弧，分别连两端正点与中间负点，只在负点相交。各取一份提升，减去它的 $\sigma$ 平移，得整闭路 $e,f$。所有 $e$ 的平移都在一份仅含两相反支点的小盘的逆像内。该逆像有 $l$ 条边界，Euler 数为 $2-l$，故亏格零，自身的交叉配对恒零。$f$ 同理。

交叉值只需看负支点处。各弧在该点的 $l$ 份提升射线交替出现，$\sigma$ 将同类射线沿圆周依次平移一格或逆一格。$e$ 连结两相邻同类射线。$f$ 的全部平移里恰有两条的端点与 $e$ 的端点交错，且对应连续两个平移指数。小盘内用弦代表，交错者的交数为 $\pm1$，其余为零。两个符号相反，由 $\sum_i\sigma^i f=0$。因此 $H(e,f)=\pm\zeta^a(1-\zeta)$。只需将 $f$ 乘一个符号及甲板幂即可得到 (1)。矩阵非退化，故以上向量给出 $K$ 基。

在第一对上置
$$
            A e_1=\zeta f_1,\qquad A f_1=e_1,
$$
其余对不动，按 $K$ 线性延拓。验 (1) 即知 $A$ 保持 $H$，因而保持 $Q$，且 $\det_K A=-\zeta$。$A$ 及其与任一甲板幂的复合把上述各测试向量送到整类。

## 2　行列式归一化

对 $\tau_j(\zeta)=\zeta^j$ 令
$$
       P_j=l^{-1}\sum_{i=0}^{l-1}\zeta^{-ji}\sigma^i,\qquad
       c=T_W(P_1v_1,\ldots,P_1v_{2p})\in K,\qquad c_j=\tau_j c .
$$
各 $P_j v_i$ 构成 $V_j$ 的基。纯 $V_j$ 槽上的 $T_W$ 是行列式的倍数。非零投影保证某一份非零，由有理性所有 $c_j\ne0$。对有理 $v,w$，
$$
 Q(P_jv,\overline{P_jw})=\tau_j(H(v,w))/l.
$$
在 $V_j$ 上按全纯与反全纯分解选基，每部分都对正定的 $\pm iQ(\cdot,\overline\cdot)$ 正交归一，故这组基的 $Q(\cdot,\overline\cdot)$ 矩阵行列式绝对值为一。由 (1)，向量 $P_j v_i$ 相对于这组正交基的换基矩阵行列式绝对值为
$$
                       |1-\zeta^j|^p/l^p .                       \tag{2}
$$

## 3　用两次整求值的差消除所有配对

对 $i=0,\ldots,l-1$ 取
$$
 t_i=T_W(\sigma^i v_1,v_2,\ldots)
        -T_W(A\sigma^i v_1,Av_2,\ldots) \in\mathbb Z .
$$
由[第 62 份](./62-cyclic-model.zh.md)第 2 节，配对部分在该差中逐项消失。$P_j$ 与 $A$ 交换，行列式部分则乘 $1+\zeta^j$，所以
$$
        t_i=\operatorname{Tr}_{K/\mathbb Q}((1+\zeta)\zeta^i c).
$$
从而 $\sum_i t_i=0$，且
$$
            l(1+\zeta)c=\sum_i\zeta^{-i}t_i
                         \in(1-\zeta)\mathbb Z[\zeta] .
$$
因 $\Phi_l(-1)=1$，$1+\zeta$ 为单位。最后得到
$$
       \boxed{\quad a=\frac{l c}{1-\zeta}\in\mathbb Z[\zeta]
                                              \setminus\{0\}.\quad} \tag{3}
$$
直接投影 $2p$ 个槽会产生较多分母。这里仅一份迹分母，来自对所有槽同时施加 $A$，且其行列式的差是单位。这一步只使用任意 $W$ 的整性，绝无必要预知 $W$ 的数值类坐标。
