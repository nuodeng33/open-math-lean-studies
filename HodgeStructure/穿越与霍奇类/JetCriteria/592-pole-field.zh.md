# 592　从邻近射影纤维向回走，水平速度只要一阶极点

取光滑射影族 $\pi:\mathcal X\to B$，局部底为复坐标球。给相对极化 $L$，先取充分高的一次固定幂并仍记为 $L$。在缩小的坐标球上平凡化 $V=\pi_*L$，用完整线性系嵌入
$$
               \mathcal X\subset B\times\mathbf P(V^\vee),\qquad
                \mathcal Y=\mathcal X\times_B\mathbf P_B(V).
$$
令 $\mathcal D=(s=0)$ 为关联超面，$\mathcal U=\mathcal Y-\mathcal D$，即 [第 588 页](./588-pole-affine.zh.md) 的迹一仿射丛族。用 $\Pi$ 表示 $\mathcal Y$ 的底映射，$p$ 映到 $\mathcal X$，$u$ 表示 $\mathcal Y$ 上第二个射影因子的 $\mathcal O(1)$。于是 $\mathcal O(\mathcal D)=p^\ast L\otimes u$。

## 一　对数切丛的消失

令 $K=\ker(\pi^* V\to L)$。有短正合列
$$
 0\longrightarrow p^*K\otimes u
       \longrightarrow T_{\mathcal Y/B}(-\log\mathcal D)
       \longrightarrow p^*T_{\mathcal X/B}\longrightarrow0 .            \tag{1}
$$
右侧满射由在 $\mathcal X$ 上局部把 $K$ 取成一枚常超平面可见。左侧由相对 Euler 列得出。具体固定标架使关联方程为 $y_0=0$，商去径向项前，切这个超面的向量场的首分量被 $y_0$ 整除。减去唯一一份径向项让它为零，其余分量便对应 $K\otimes u$。

将 (1) 扭以 $\mathcal D$。在任一纤维，左项的一次上同调为
$$
          H^1(X_b,K_b\otimes L_b)\otimes H^0(\mathbf P(V_b),u^2)=0.
$$
用的是 $H^1(X_b,L_b)=0$ 与乘法 $V_b\otimes V_b\to H^0(X_b,L_b^2)$ 满射。后者也可沿 $X_b^2$ 的对角理想张 $L_b\boxtimes L_b$ 用 Serre 消失。右项一次上同调由 $H^1(X_b,T_{X_b}\otimes L_b)=0$ 得到。各条件可先在中心保证，再用上半连续性缩小底。因此
$$
           H^1(Y_b,T_{Y_b}(-\log D_b)(D_b))=0 .                           \tag{2}
$$

## 二　沿一段只付 $R$ 倍

总对数切丛到 $\Pi^*T_B$ 满射，核即 (1) 中项。再扭以 $\mathcal D$，由 (2)、适当映射的上同调换底与小球为 Stein，$s\,\partial_{b_j}$ 可以提升为总对数切丛扭以 $\mathcal D$ 的全纯截面。具体 $R^1\Pi_*$ 的相应项为零，再对直像短正合列用 Cartan B 即可。除以 $s$ 得 $\mathcal U$ 上投到 $\partial_{b_j}$ 的全纯向量场 $G_j$。

在局部坐标 $(b,w,y)$ 中，$D_b$ 由 $w=0$ 定义，$y$ 是余下的纤维坐标。有
$$
             G_j=\partial_{b_j}+a_j(b,w,y)\partial_w
                         + \sum_i w^{-1}c_{ji}(b,w,y)\partial_{y_i}
$$
其中各系数光滑全纯到边界。在 $\rho\asymp r$ 的统一缩放盒中，取 $rw$ 为坐标，以上场及一阶导数至多 $Cr$。这里 $\rho$ 为矩阵 Frobenius 范数，在这些盒中 $\rho/r$ 与其倒数均一致光滑有界。沿 $D$ 的对数切条件避免了法向处多付一次 $r$。

取底的一个稍小紧部，$b,b'$ 足够近，$\epsilon=R|b'-b|\le c$，其中 $R\ge2$，$c$ 足够小。沿直线提升，即解时间区间 $[0,1]$ 上场 $\sum_j(b'_j-b_j)G_j$ 的方程。每一点从统一缩小的盒起步，位移以及导数离单位之差至多 $C r |b'-b|$，全程停在较大盒中。紧部同理。唯一性及反向积分给出双全纯到像的映射
$$
                   \Phi: U_{b,R}\longrightarrow U_{b',(1+C\epsilon)R}.
$$
其微分的欧氏奇异值都在 $[1-C\epsilon,1+C\epsilon]$ 内，常数不随 $R$ 变。确实将两端的仿射坐标除以 $r$ 后，它们在盒中的坐标式及前两阶导数一致有界，垂直微分有正的一致最小奇异值，用第 585 页的 $P\rho^2$ 恒等式或直接用 Segre 嵌入。故比较两端微分只需上述同一盒中的一阶控制。

沿全部中间时间都如此，复合各次投到 $X$ 的箭头，与底的光滑平凡化放在一起给出到原投影的同伦。因此在所有次数，$\Phi^\ast$ 与秩一仿射丛给出的 Gauss–Manin 平移完全一致。这里比较的是两个球截部的通常上同调，未把不适当映射当作同调推前。
