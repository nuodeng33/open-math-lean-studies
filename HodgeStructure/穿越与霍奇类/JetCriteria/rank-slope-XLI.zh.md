# 任意多重数与任意有限表长共用同一扭转下界

**工作手证。** 这里把 W1362 中选扭转的顺序加强。记 $X$ 光滑连通复射影，$n=\dim X\ge2$，$H$ 很丰沛。先固定有限列非零实际丛 $G_1,\ldots,G_u$。存在一个只依赖这张列、$X,H$ 的 $d_0$，使以下陈述成立。

对任意 $d\ge d_0$，再任取任意长的有限表
$$
  F_i=\bigoplus_{\alpha=1}^u G_\alpha^{\oplus m_{i\alpha}},
   \qquad r_i=\operatorname{rk}F_i\ge n,\qquad b_i=r_i+n .
$$
**允许所有重数及表长在 $d$ 之后确定，并可依赖 $d$ 而无界增长。** 对一般选择的
$$
         \sigma_i:\mathcal O_X^{b_i}\to F_i(dH)
$$
各映射处处满，其核 $S_i$ 为秩 $n$ 的丛，且
$$
       \operatorname{End}(S_i)=\mathbb C,\qquad
                 \operatorname{Hom}(S_i,S_j)=0\quad(i\ne j).        \tag{1}
$$
若 $r_i\ge3n$，还可取 $S_i^\vee$ 很丰沛。

## 一　固定点数的同时插值

在同一稠密开部 $U$ 选 $H,G_\alpha$ 的代数标架。对每一对 $G_\alpha,G_\beta$ 取 $\operatorname{Hom}_X(G_\alpha,G_\beta)$ 的所有矩阵条目，各条目视为 $\mathcal O(U)$ 中函数。把这些函数与常数共同张成的有限维空间记作 $B_0$。在 $U$ 取有限多个互异闭点，使 $B_0$ 到这些点的求值单射，逐个点降低剩余核即可。再添三枚不同点。

取 $d_0$ 足够大，使在这些固定点上 $G_\alpha(dH)$ 的各份求值同时满，且整体生成，并有
$$
      H^j(X,G_\alpha^\vee(-dH))=0\qquad (j=0,1)
$$
对一切 $d\ge d_0$ 成立。后者用 $n\ge2$、Serre 对偶和消失。所有 $F_i$ 都继承这些性质，倍率无关。一般 $\sigma_i$ 处处满，因为固定点上的降秩余维 $n+1$。

据 W1362，(1) 化为控制矩阵对
$$
 A\in\operatorname{Hom}(F_i,F_j),\qquad
 C:\mathbb C^{b_i}\longrightarrow\mathbb C^{b_j},\qquad
                  A(dH)\sigma_i=\sigma_j C .                      \tag{2}
$$
这是因为 $S_i\to\mathcal O_X^{b_j}$ 唯一延到 $\mathcal O_X^{b_i}$，并且映入 $S_j$ 正等价于诱导右侧的 $A$。以下只需在一份特选截面表上压低解空间维数，截面本身暂时无需处处满。

* 在全部原求值点，规定每份 $\sigma_i$ 为 $(1_{r_i},0)$。按 $\mathbb C^{b_i}=\mathbb C^{r_i}\oplus\mathbb C^n$ 分块，(2) 给 $C_{12}=0$，$A_x=C_{11}$。每个条目属于 $B_0$，故 $A$ 在整个 $U$ 上为这一常矩阵。
* 在第一枚新增点取 $\sigma_i=(D_i,0)$，其中所有 $D_i$ 为对角阵，同份及不同份之间一切对角元两两互异。于是 $C_{11}D_i=D_j C_{11}$，不同份时 $C_{11}=0$，同份时只能为对角阵。
* 在第二枚新增点取 $\sigma_i=(P_i,0)$，$P_i$ 为完整的循环置换，同份的 $C_{11}$ 于是为标量。
* 在最后一点取 $\sigma_i=(0,J_i)$，$J_i:\mathbb C^n\to\mathbb C^{r_i}$ 单。故 $J_j C_{21}=0,\ J_j C_{22}=A_x J_i$，迫使 $C_{21}=0$，且 $C_{22}$ 在同份时为前述标量，不同份时为零。

由此 (2) 的解空间维数可同时压至最小。有限维线性方程满秩是开条件，和满射条件在同一不可约参数空间相交，故 (1) 成立。这里只在固定 $d$ 后对任一给定有限表取一般参数，未主张存在同一份系数同时服务不可数多张表。

## 二　很丰沛可以一起要求

再增加 $d_0$ 使每份 $G_\alpha(dH)$ 分离每个长度二子概形上的截面。只须把整体生成的一扭再乘很丰沛的一扭。于是任意 $F_i(dH)$ 也满足。

固定 $i$，记 $r=r_i$。若有非零常向量 $v\in\mathbb C^{r+n}$，使 $\sigma_i v$ 在某份长度二子概形上为零，固定 $[v]$ 和该子概形后对 $\sigma_i$ 有 $2r$ 个独立条件。长度二子概形空间维数至多 $2n$，因为两点和单点带一条切向分别给 $2n$ 和 $2n-1$ 维。若 $r\ge3n$，
$$
                            (r+n-1)+2n<2r .
$$
故一般没有这样的 $[v]$。

以 $\mathbf P(S_i)$ 参数化一维子空间。包含于平凡丛给态射
$\mathbf P(S_i)\to\mathbf P^{r+n-1}$。在 $[v]$ 的概形纤维正是 $\sigma_i v$ 的零概形。因此每个几何纤维为空或单个约化点。其为适当拟有限故有限，逐点 Nakayama 得结构层映射满，即为闭嵌入。拉回超平面即 $\mathcal O_{\mathbf P(S_i)}(1)$，所以 $S_i^\vee$ 很丰沛。若表内全部 $r_i=r$，还可在同一个 $\mathbf P^{r+n-1}$ 中要求这些像两两不交。固定 $[v]$ 与 $x,y\in X$，$\sigma_i(x)v=\sigma_j(y)v=0$ 在 $i\ne j$ 时仍给 $2r$ 个独立条件，维数计算相同。
