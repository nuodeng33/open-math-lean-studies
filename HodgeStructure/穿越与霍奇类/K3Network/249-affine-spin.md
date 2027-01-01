# 把固定半旋量位移到一张维数一百七十二的仿射二次曲面

取 [237](./237-fixed-spin.md)、[239](./239-fixed-parameter.md) 的 $S,\lambda,U$。置 $r=86$，$n=r+1=87$。标准双曲空间的两列在作一次基变换后记为
$$
                       v=(a_0,a_1,\ldots,a_r\,;\ b_0,b_1,\ldots,b_r).
$$
可以同时取该基使
$$
         v'=(1,0,\ldots,0\,;\ c,0,\ldots,0),\qquad
                    \lambda=b_0+c a_0,\qquad c\in S^\times .
$$
因为 $c=q(v')$ 为单位，第一份分量生成一条直和子线，在第二份分量的核中取一组补基即可。所用 $\operatorname{GL}_n$ 作用在向量及其对偶上，其外幂实现 Clifford 作用的交织，且不交换奇偶性。在各节点变量的一阶项仍给 $174$ 维切空间的基。

取仿射光滑二次曲面
$$
           Q=\{(x_1,\ldots,x_r,y_1,\ldots,y_r,z):
                                 \sum_i x_i y_i=z(1-z)\}.
$$
实际的正则映射 $\psi:U\to Q$ 为
$$
               x_i=c a_i/\lambda,\qquad y_i=-b_i/\lambda,\qquad
               z=c a_0/\lambda,\qquad 1-z=b_0/\lambda .                \tag{1}
$$
它将 $U$ 上的固定 $\mathcal P$ 识别为 $Q$ 上由一列
$$
                (z,x_1,\ldots,x_r\,;\ 1-z,-y_1,\ldots,-y_r)
$$
所给奇到偶 Clifford 像丛 $\mathcal V$ 的拉回。上列处处非零且迷向。
核对同构只需把外乘的系数乘 $c$、收缩系数不变。具体在 $\Lambda^{2j}$ 和 $\Lambda^{2j+1}$ 上都乘 $c^j$，奇次 $2j+1$ 到偶次 $2j+2$ 的外乘项恰增加 $c$，收缩到 $2j$ 的项不变。再整体除 $\lambda$ 不改像。

## 一　仅一条线，也可直接用一张仿射平面

这里
$$
       \widetilde K_0(Q)_{\mathbb Q}
           =\mathbb Q\big([\mathcal V]-\operatorname{rk}\mathcal V\big)
           =\mathbb Q[\mathcal O_{L_1}],
               \quad L_i=\{x=0,\ z=i\}\simeq\mathbf A^r .
                                                                    \tag{2}
$$
确实在 $x\ne0$ 处，向 $(x,z)$ 投影为一份秩 $r-1$ 的仿射丛，底为 $\mathbf A^{r+1}$ 的开部，故正余维 Chow 群全零。闭补集 $L_0\amalg L_1$ 的 Chow 群仅由各自基本类生成。两者之和为零，因为它是平凡丛中正则截面 $x$ 的零点类。由局部化及光滑簇上有理 Chern 同构，约化 $K_0$ 至多一维。第 [240](./240-first-sphere.md) 份的实球面读数使 $\mathcal P$ 的约化类非零，故 (2) 成立。

因此 [237 式 (1)](./237-fixed-spin.md) 中可将 $\mathcal P$ 换成
$$
                   [\mathcal O_{\{a_1=\cdots=a_r=b_0=0\}\cap U}].
$$
这里不必取导出交的交错剩余。事实上在 $Q$ 的 $z\ne0$ 处，$x=0$ 自动给 $z=1$。拉回后的 $a_1,\ldots,a_r$ 是正则序列。
在每个标点完成后由一组参数及唯一关系 $\sum a_i b_i=0$ 可直接检查，忠实平坦性及局部化给出所需结论。再由 $z\ne0$ 得 $a_0$ 可逆，故 $b_0=0$。这就验证了上式的普通结构层。

## 二　为什么还要做一次升维

整群的一个更强标准结论是 $\widetilde K_0(Q)\simeq\mathbb Z$，有一份秩 $86$ 的实际丛给生成元，见 [Asok、Doran、Fasel 定理 4.3.4 与 4.3.6](https://arxiv.org/pdf/1408.0413#page=22)，将他们的 $z$ 改为 $-z$ 并相应改换一列的符号。当前检验只需 (2) 这一有理结论。

原来的 Laurent 判定在 $U$ 上使用秩 $2^{86}$ 标架才能直接写下过渡矩阵。下一页在 $Q\times\mathbb G_m$ 上只用一枚长度 $87$ 的可补行，检验它的 $K_1$ 类是否可在两侧分开。这样不必在 $S$ 上写出完整的外代数大矩阵。
