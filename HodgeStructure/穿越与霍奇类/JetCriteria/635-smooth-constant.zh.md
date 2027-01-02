# 光滑零点族删去全部奇异参数后的整系数商

本组给主册 1793–1802 的独立加强。先对任意秩不超过底维数的向量丛计算。高余维和附乘另一张簇时，不以有理平均消去取标记的次数。

设 $S$ 是光滑连通复射影簇，$d=\dim S\ge1$。$E$ 秩 $1\le e\le d$。给一份常向量空间 $V$，$\dim V=N$，及线性系
$$
                V\longrightarrow H^0(S,E).
$$
允许有核。使用以下足量条件。

* $N-e>d$，$N>(d+1)(d+e)+e$。对任意长度至多 $(d+1)^2+1$ 的零维子概形 $T\subset S$，$V\to H^0(T,E|_T)$ 满。
* 任选有限批固定的系数超平面要求删去，至少一张。每批中的单张超平面在每个 $x$ 上仍生成 $E_x$。也允许只给一张。

令 $K=\ker(V\otimes\mathcal O_S\to E)$，按直线约定取
$$
 G=\mathbf P_S(K),\qquad g:G\to S,\qquad
 \pi:G\to\mathbf P(V),\qquad \xi=c_1(\mathcal O_G(1)).
$$
点 $(x,[c])$ 表示 $s_c(x)=0$。称 $y$ 为坏点，若 $s_c(y)=0$ 且 $d_ys_c:T_yS\to E_y$ 不满。设 $G^+$ 是 $G$ 上去掉指定系数超平面、再去掉**存在任何坏点**的全部参数的逆像后所得开部。若 $R$ 为任意光滑复拟射影簇，下文用通常整数 Chow 群。对所有 $p$ 同时有
$$
 \boxed{\quad
 \mathrm{CH}^p(G^+\times R)
     \simeq \left[
          \mathrm{CH}^*(S\times R)\big/
           (c_j(T_S-E): d-e<j\le d)
                \right]^p .
 \quad}                                                            \tag{1}
$$
同构从右至左由 $g^*$ 给出，因而兼容整环结构和其余位置上的运算。$S,E,V$ 一次选好，不再依赖 $p,R$。证明分在本页及以下两页。

## 一　大余维支撑在任意附乘后都不贡献常数项

写 $r=\operatorname{rk}K$。射影丛公式给
$$
       z=\sum_{i=0}^{r-1}\xi^i(g\times 1)^*z_i
                     \in\mathrm{CH}^p(G\times R).
$$
若 $z$ 可支撑在 $B\times R$，其中 $B\subset G$ 闭、$\operatorname{codim}_G B>d$，则 $z_0=0$，不论 $p,R$。

固定很丰沛 $H$，写 $h=c_1(H)$。全部足够大的整数 $a$ 上 $K\otimes H^a$ 整体生成。一般截面无零点，因为 $r>d$。它所定的图 $\sigma_a:S\to G$ 还可完全避开 $B$。在每个 $x$，截面值落入 $B_x$ 的仿射锥的非零部，给出的关联维数在全部参数中至多为
$$
       h^0(K\otimes H^a)-r+\dim B+1
       =h^0(K\otimes H^a)+d-\operatorname{codim}_G B.
$$
故一般参数可取。由 $\sigma_a^*\xi=ah$，在 $\mathrm{CH}^p(S\times R)$ 中得到
$$
                 0=\sum_{i=0}^{r-1}a^i h^i z_i .
$$
作为任意阿贝尔群值的多项式序列，其 $r$ 次前向差分恒零，递推最左端的系数是 $(-1)^r$。从任一段连续 $r$ 项零值倒退到 $a=0$，得 $z_0=0$。没有把 Vandermonde 行列式倒过来，也不需要消挠。

## 二　固定的系数超面

每处待删的系数超面在 $G$ 上为一个子射影丛，法向是 $\mathcal O(1)$ 的限制。由投影公式与射影丛公式，其推来的全部项正好张成 $i=1,\dots,r-1$ 的位置。因此以下只核对支撑在坏参数上的类所给的常数项。整个开部上 $\xi=0$。

特别地，若闭集的某个不可约子簇在附乘后向 $G$ 的像闭包余维大于 $d$，即使其在 $G\times R$ 中是很高余维的非外积关联，第一节已经将它的常数项逐个消去。故后续只需处理向 $G$ 的像闭包余维至多 $d$ 的情形。
