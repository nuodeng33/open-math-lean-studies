# 标记点自己是坏点时，全部损失由虚切丛高阶陈类给出

沿[635](./635-smooth-constant.zh.md)，把存在某个坏点的闭集记为 $B$，把 $x$ 自己是坏点的闭集记为 $B_0\subseteq B$。坏点条件是相对一阶喷射的条件，这两份闭性也由适当投影可见。写
$$
               J=(c_j(T_S-E): d-e<j\le d).
$$

## 一　自己的坏点

令 $P=\mathbf P_S(E^\vee)$，典范直线 $\ell\subset E^\vee$，$z=c_1(\ell^\vee)$。在 $G\times_S P$ 上，标记 $\ell$ 消掉 $d_x s_c$，得到一份闭关联 $D_0$。这是 $P$ 上射影丛，因为要求 $s_c(x)=0$ 且 $\ell\circ d_x s_c=0$ 共 $e+d$ 条独立线性条件。由[635](./635-smooth-constant.zh.md) 的喷射假设，秩处处确切。相对 $G\times_S P$ 的类为
$$
                c_d(T_S^\vee\otimes\ell^\vee\otimes \mathcal O_G(1)).
$$
任一整子簇支撑在 $B_0\times R$，都能从 $D_0\times R$ 整系数推出。在泛点上核中一条直线可用线性代数选到，取图闭包即可，泛度一。

用两次射影丛公式，推前后在 $\xi$ 的常数项中，全部贡献由以下各式作用于 $\mathrm{CH}^*(S\times R)$ 给出。这里 $u:P\to S$。
$$
 \begin{aligned}
  u_*\!\left[z^i c_d(T_S^\vee\otimes\ell^\vee)\right]
     &=\sum_a c_a(T_S^\vee)\,s_{d-e+1+i-a}(E^\vee)\\
     &=(-1)^{d-e+1+i} c_{d-e+1+i}(T_S-E),
              \qquad 0\le i<e ,
 \end{aligned}
$$
其中 $s(F)=c(F)^{-1}$。说明取常数项的顺序。对来自 $P\times R$ 的项先乘所列顶陈，出现的 $\xi$ 次数至多 $d<\operatorname{rk}K$，故无射影丛关系的回卷。带正次 $\xi$ 的源项直接在去系数超面的开部消失，不必先展开。这样得到的理想恰为 $J$。也可反向看，在 $G^+$ 上从 $g^*T_S$ 到 $g^*E$ 已由一枚非零坐标平凡化后给出实际满射，所以 $J$ 落在核内。

## 二　不是自己的坏点

设 $Z\subset G\times R$ 是在 $B\times R$ 内的整子簇，其 $G$ 投影的闭包余维至多 $d$，一般点不在 $B_0\times R$。则在其几何泛点处恰有 $k$ 枚不同坏点，其中
$$
                         1\le k\le d .
$$
事实上对 $j\le d+1$，先在 $S$ 上取 $x,y_1,\ldots,y_j$ 全相异，在各 $y_i$ 上给 $\ell_i\subset E^\vee_{y_i}$。同时取 $s_c(x)=0$ 和每个坏点所需的 $e+d$ 份条件。至多用 $1+(d+1)^2$ 个长度，独立。关联维数为
$$
         d+j(d+e-1)+N-1-e-j(e+d)=\dim G-j .
$$
若非孤立或有至少 $d+1$ 枚，取 $j=d+1$ 即矛盾。

在 $Z$ 的函数域以上，这 $k$ 枚坏点取约化后为有限可分点集。每个点在其剩余域中选一条核线，所有共轭点随之给出标记。所得**无序**配置在 $Z$ 的函数域上有定义。这比在所有坏点中只选一枚再除以某个次数多保留了整数信息。
