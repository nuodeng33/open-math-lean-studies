# 高宽度成员的局部分布正好是一份顶陈形式

用[第 212 份](./212-counting.zh.md)的 $a=2e-1,c=e-1,R=a+c$。局部固定 $\Lambda,V,H$，令 $\mathcal A$ 为全纯正子丛 $A_t$，$\mathcal Q=(B\times V)/\mathcal A$ 为秩 $c$ 的商。它用 $H$ 正交补上的 $-H$ 度量。第 212 份的分布测度为
$$
           \boxed{\quad
                d\mu=\frac{\pi^R}
                   {6(\sqrt3/2)^R\,\zeta_K(R)\,R!}
                            c_c(\mathcal Q^\vee).\quad}                \tag{1}
$$
右边为该度量的 Chern–Weil 形式。$\mathcal Q^\vee$ 通过交型对应于相反角色的全纯子丛。这里用 $B$ 表示参数空间，式中的 $\pi$ 为圆周率。

## 1. 一个永久式

在给定底点取 $H$ 标准正负正交标架。附近的 $A_t$ 由从正空间到负空间的全纯图矩阵 $Z(t)$ 给出，在标记点 $Z=0$。以 $t_j$ 表示移动的分支坐标。按第 193 份的变分计算，
$$
                   dZ=\sum_{j=1}^c w_j l_j\,dt_j ,
$$
其中 $l_j$ 是正空间的求值线性泛函，$w_j$ 是负空间中来自另一份求值的列向量，已吸收非零局部常数。令 $U=(w_1,\ldots,w_c)$，$G_{ij}=l_i l_j^*$。

将子丛总空间映到平坦空间的局部式为 $(t,f)\mapsto(f,Z(t)f)$。在标记点，其复 Jacobian 除了符号即为 $\det U\prod_j l_j(f)$。实 Jacobian 为模平方。于是纤维积分为
$$
   |\det U|^2
      \int_{\|f\|\le1}\prod_{j=1}^c|l_j(f)|^2\,dL(f)
              =\frac{\pi^a}{(a+c)!}|\det U|^2\operatorname{per}(G).    \tag{2}
$$
其中 $\operatorname{per}(G)=\sum_{\tau\in S_c}\prod_i G_{i,\tau(i)}$。先对 $e^{-\|f\|^2}dL(f)$ 积分，展开后每坐标只有全纯次数与反全纯次数相等者保留，次数 $k$ 时积分为 $\pi k!$。这些阶乘正好计入所有匹配，故结果为 $\pi^a\operatorname{per}(G)$。再按齐次度 $2c$ 作径向积分，换到单位球时除以 $(a+c)!$，得证。由于各 $l_i$ 非零且 $U$ 可逆，(2) 处处严格为正。

## 2. 对应的向量丛

在商的平凡化 $[(x,y)]\mapsto y-Zx$ 下，诱导的正定度量矩阵为 $(1-ZZ^*)^{-1}$。所以在 $Z=0$，商丛的陈联络曲率为 $-dZ\wedge dZ^*$，其对偶曲率为 $dZ\wedge dZ^*$ 的转置。取 $\det(\frac{\mathrm i}{2\pi} dZ\wedge dZ^*)$ 得
$$
                  c_c(\mathcal Q^\vee)
                     =\pi^{-c} |\det U|^2\operatorname{per}(G)
                                     \prod_{j=1}^c d^2t_j .
$$
确实中间矩阵为 $(G_{ij}dt_i\wedge d\bar t_j)$，每个置换产生的外微分符号与行列式符号抵消。$d^2t_j$ 表示相应复坐标的通常面积。与 (2) 及第 212 份的格点归一化相乘即得 (1)。

这是密度的局部公式。为了数到整个参数空间，仍须证明靠近分支点碰撞处没有同阶数量的计数逃逸。
