# 单点表示的矩阵读数对所有自同态线性，并允许跨丛作循环换位

沿 134，固定 $m=2$，$P$ 为 $B_2=B[\epsilon]/(\epsilon^2)$ 上实际丛。现在允许**任意** $\mathcal O_{B_2}$ 线性自同态 $N$，定义
$$
             \sigma_P(N)=j_p(\Gamma_2(P,N)).
$$
每份 $N$ 都满足常数域上的首一多项式，因为 $B_2$ 适当，故图层仍可沿无穷远延零并完美。

## 一　线性

令 $V=\operatorname{End}_{B_2}(P)$。在仿射参数空间 $V$ 上作通用图，取 $x-N$ 的同一两项消解。适当地解释延零时，使用 $N$ 在有限维代数 $V$ 上左乘的特征多项式。由 Cayley–Hamilton 并代入单位，该多项式杀掉 $N$，各系数对参数是正则函数。其在 $\mathbf P^1$ 上齐次化后不经过无穷远。因此整个通用图的延零完美。陈特征先取 $V$ 为底的相对普通微分，再限系数到约化曲线及取 Künneth 分量，给出 $V$ 上的正则函数，值在 $H^p(B,\Omega_B^p)$ 中。逐点限制时恰为 $\sigma_P(N)$，因 $x-N$ 的首一消解在每次换底后仍计算图层。

对 $s\ne0$，在 $2C$ 上令 $x\mapsto s x$，$\epsilon$ 不动。这源于 $[x_1:y_1:w:t]\mapsto[x_1:s^2y_1:s w:t]$，因为 $t^2=0$，在二层保持方程。它是 $(x,\epsilon)\mapsto(sx,s\epsilon)$ 后接 $\epsilon\mapsto\epsilon/s$。第一步来自保持两族的 $S$ 上自同构，普通反号读数不变。第二步作推前等于沿逆映射拉回，读数乘 $s$。两步的推前把图层送到 $sN$ 的图层，故
$$
                  \sigma_P(sN)=s\,\sigma_P(N).
$$
正则函数齐次一次即线性。这里需要任意复常数，不将 $K_0$ 预先看成复向量空间。

## 二　循环换位

$\sigma$ 对直和相加，对自同构共轭不变。将 $u:P\to Q$、$v:Q\to P$ 放入 $P\oplus Q$ 的相反角，沿 $1+s u$ 作共轭取一次项，得到
$$
                         \sigma_P(vu)=\sigma_Q(uv).                 \tag{1}
$$
若 $P=P_0\otimes\mathbb C[\epsilon]/\epsilon^2$ 为常丛变形，写 $N=n+\epsilon A$。常数项的图从 $C$ 经收缩拉回，故反号为零。由线性与 134 式 (2)，
$$
             \sigma_P(N)=\tfrac12\sum_{\alpha}
                            \alpha\,\operatorname{ch}_p((P_0)_\alpha),
$$
右边按 $A$ 分解；$n$ 与 $A$ 不必交换。

## 三　可检验的线性方程

把 $P$ 沿 $B_2\to B$ 推下为 $M$，$\epsilon$ 的作用改记 $d$，有
$$
  0\longrightarrow U\xrightarrow{i}M\xrightarrow{q}U\longrightarrow0,\qquad
       U=P/\epsilon P,\quad d=iq,\quad qi=0.
$$
设 $n$ 是 $N$ 在 $U$ 上的约化。若存在 $h\in\operatorname{End}_B(M)$ 使
$$
                               n=qhi,                              \tag{2}
$$
则 $\sigma_P(N)$ 在复代数张成中。式 (2) 只是在有限维复向量空间解线性方程。它允许 $n$ 非零，且无需 $P$ 常变形。

具体取 $Q=M\otimes\mathbb C[\epsilon]/\epsilon^2$，定义
$$
        u(m)=d m+\epsilon m,\qquad
        v(a+\epsilon b)=h a+d h b .
$$
两箭头都是 $B_2$ 线性的，$vu=hd+dh$，$uv=dh+\epsilon h$。后者在常变形上，故由 (1) 贡献 $h$ 的加权陈特征。前者约化为 $qhi$，所以 $N-vu=iAq$，其中 $A\in\operatorname{End}_B(U)$ 存在且唯一。这项直接适用 134 式 (2)。合并给出
$$
      \boxed{\ \sigma_P(N)=
       \tfrac12\sum_\alpha\alpha\,\operatorname{ch}_p(M_{h,\alpha})
       +\tfrac12\sum_\beta\beta\,\operatorname{ch}_p(U_{A,\beta})\ } .
$$

还可把 (2) 放宽到 $n$ 落在所有 (2) 的像与可提升自同态的交换子张成之和，先沿原迹扣掉交换子即可。对于一个任意的 $P$，若两份提升有相同的 $n$，两读数之差在复代数张成内。固定 $U$ 后 $P$ 由一份自扩张 $\zeta\in\operatorname{Ext}^1_B(U,U)$ 确定，允许提升的 $n$ 恰满足 $n\zeta=\zeta n$。这由短正合列上给定两端自同态的提升判据直接得到。因此普通读数模去复代数张成后的困难已能集中到一对可交换的零次和一次自同态。
