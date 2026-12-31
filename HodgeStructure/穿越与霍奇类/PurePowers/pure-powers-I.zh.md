# 任意有限批有理 Chow 类分别是同一张全对称覆盖上的单个除子幂推前

独立工作稿，手证。先给精确构造，再单列[标量消去](./pure-powers-II.zh.md)与[秩和扭转的选择顺序](./pure-powers-III.zh.md)。主稿第 1126、1127 份的全部几何检验仍适用。这里的关键变化是每个输入只有**一枚除子的一个纯幂**，所有输入共用一张覆盖。

## 1 定理

设 $X$ 光滑连通复射影，维数 $n\ge1$，选很丰沛类 $L$。给定任意 $r\ge1$ 份有理 Chow 类
$$
         z_i\in {\rm CH}^{p_i}(X)_{\mathbb Q},
               \qquad 1\le p_i\le n,\quad 1\le i\le r .
$$
允许同一次数、任意符号和零类。则存在同一张光滑连通复射影簇 $Y$ 到 $X$ 的有限平坦满射 $f$ 和有理除子类 $D_i$，使
$$
                   \boxed{\qquad f_*(D_i^{p_i})=z_i
                             \quad(1\le i\le r).\qquad}             \tag{1}
$$
覆盖可取几何单值为完整对称群，任意连通有限 étale 换底后仍连通。若 $n\ge3$，$\rho(Y)-\rho(X)=r$ 且 $D_i$ 模旧除子为一组基。这里是给定清单长度的一种充分增量，未主张对每张清单均最小。除子允许有理系数，未要求丰沛或有效。

## 2 预留的丛与共同覆盖

写 $d_0=\operatorname{lcm}(1,\ldots,n)$。在
$$
              M=X\times\prod_{i=1}^r\mathbb P^{h_i}
$$
上以 $v_i$ 表示各射影空间的超平面。记 $H=\sum h_i$。把一批固定的实际丛 $F_b$ 分为 $r$ 组，组号记为 $i(b)$。每一份来自 $X$，其秩 $R_b$ 是 $d_0$ 的正倍数，且
$$
             [F_b]= R_b[\mathcal O_X(-a_bL)]+\beta_b,\qquad
                       {\rm rk}\,\beta_b=0 .
$$
它们及各组总秩均按第三页在**全部可调参数以前**确定。令
$$
             h_i=\mathbf1_{i=r}+\sum_{i(b)=i}R_b,\qquad
                         h_i\ge n+1 .
$$
取所有系数严格为正的有理线性式 $\ell_i(w)=\sum_j k_{ij}w_j$。另取 $\ell_0(w)=\sum_j b_j w_j$ 及正有理数 $b_0$，此处的 $b_j$ 是标量，与丛的下标无关。还取有理数 $x_i$。这些常数按第二页确定。令 $q,k$ 充分大的正整数，$k$ 为一个 $d_0$ 次幂。写 $w_j=kv_j$。给每份丛取有理正数 $\lambda_b$，其取值规则写在第三页。构造 $M$ 上的丛
$$
 \mathcal F=
     \mathcal O\big(q b_0L+\ell_0(w)\big)\ \oplus\
     \bigoplus_b
     \left(F_b\otimes\mathcal O\big((a_b+q\lambda_b)L+
                         \lambda_b\ell_{i(b)}(w)\big)\right).          \tag{2}
$$
所选各扭转都为整且可任意大。取一般截面零集为 $Y$，秩正好 $H$，因此预期维数 $n$。

## 3 只剩一份按余维三角的 Chow 计算

为简写，记 $U_i=\ell_i(w)+qL$，$U_0=\ell_0(w)+q b_0L$。由虚丛扭转的陈类公式，
$$
 \begin{split}
 c_H(\mathcal F)&=\left(\prod_b\lambda_b^{R_b}\right)\mathcal P,\\
 \mathcal P&=U_0\prod_b
   \left[
      U_{i(b)}^{R_b}\sum_{t=0}^n
        \frac{c_t(\beta_b)\lambda_b^{-t}}
             {(U_{i(b)}+a_b\lambda_b^{-1}L)^t}
   \right] .
 \end{split}                                                        \tag{3}
$$
这里 $c_0=1$。各分母只表示在 $L$ 的次数上展开的形式记号。若 $R_b\ge n$，每个保留项的分母已被前面的 $U_{i(b)}^{R_b}$ 消去，因为额外的 $L^\nu$ 项须满足 $t+\nu\le n$。不在 Chow 环中真的求某个除子的逆。

目标是同时使
$$
                  [w^h](w_i-x_i qL)^{p_i}\mathcal P=z_i,           \tag{4}
$$
$[w^h]$ 取每个 $w_i$ 的次数恰为 $h_i$。由 $w_i=kv_i$ 和正则零集公式，(4) 即给
$$
       f_*\big((kv_i-x_iq f^*L)^{p_i}\big)
                    =k^H \left(\prod_b\lambda_b^{R_b}\right)z_i .
$$
右端的公共标量是正有理数的 $d_0$ 次幂，因每个 $R_b$ 均为 $d_0$ 的倍数，$k$ 也是这种幂。逐个除回相应的 $p_i$ 次方根，即得 (1)。

在 (3) 中把所有 $\beta_b$ 换成零所得
$$
               \mathcal P_0=U_0\prod_i U_i^{h_i-\mathbf1_{i=r}} .
$$
[下一页](./pure-powers-II.zh.md)选择常数使
$$
          [w^h](w_i-x_i qL)^{p_i}\mathcal P_0=0
                             \qquad\text{对全部 }i .                 \tag{5}
$$
因此 (4) 的其它各项都含至少一枚 $c_t(\beta_b)$，$t>0$。这将使所有校正参数的增长严格慢于 $q$，从而最终的几何正性不受破坏。

若 $\beta_b$ 的首个可能非零陈次数为 $p$，则它对 (4) 中 $p_i<p$ 的读数无影响，而对 $p_i=p$ 的读数仅增加
$$
                    M^{(p)}_{i,i(b)}\,\lambda_b^{-p}c_p(\beta_b),
$$
其中
$$
 M^{(p)}_{ij}=[w^h]\,w_i^p\ell_0(w)
                           \prod_t\ell_t(w)^{h_t-\mathbf1_{t=r}-p\mathbf1_{t=j}}.
                                                                        \tag{6}
$$
因 $h_i\ge n+1$，右端为多项式。理由是 $c_p$ 已把 $X$ 的余维用满，任何额外的 $L$ 或更高正次项都不会出现在此系数内。第二页确保每个 $M^{(p)}$ 都可逆。由此逐阶选取 $\lambda_b$，精确做出 (4)，见[第三页](./pure-powers-III.zh.md)。

## 4 几何要求

(2) 中每枚固定丛的水平和所有竖直扭转同时趋于正无穷。由此 $\mathcal F$ 丰沛，任意 $n+1$ 个互异点值、任意一点的二阶喷射及任意两点各自的一阶喷射均可指定。在 $X$ 任一纤维上顶陈数是正数，因为各竖直线性式的系数严格为正。故任何一般截面在各纤维有零点。逐点横截、同一纤维内 $n+1$ 个互异点的维数估计、奇迹平坦性，给 $Y$ 光滑且 $f$ 有限平坦满射。按主稿第 1127 份的论证，对任意连通有限 étale 盖同时有零集连通，$n\ge3$ 时二次限制同构给新增 Picard 数恰为 $r$。新除子的辅助系数构成可逆对角阵。

按纤维垂直一阶与二阶喷射计数，余秩至少二、核方向二阶也消失、同一底点有两枚不同临界原像的坏值各在底余维至少二。每个分歧除子的通点惯性是一枚换位。换位正规闭包的轨道集若非单点，便给出非平凡有限 étale 中间盖，与换底后连通性矛盾。故单值是整个对称群。
