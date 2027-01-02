# 从任意光滑簇到一张矩阵。跳跃只容许一维核

沿主册 W1774–76。$S$ 连通光滑复射影，维数 $d\ge2$，$A=H^0(L), B=H^0(L^2), N=\dim B-1$；充分高时再要求 $N\ge d+3$。用主册 $N$ 枚一般行 $(a_i,b_i)$ 及 $2\times2$ 对称矩阵 $M_i(x)$，$x\in B^\vee$。置
$$
          U=(\mathbf P^1)^N,\qquad
          E=\bigoplus_{i=1}^N\mathcal O_U(-e_i)\otimes\mathbf C^2 ,
$$
其中 $e_i$ 表第 $i$ 份射影直线的位置。考虑
$$
 \begin{aligned}
  \varphi^\vee:B^\vee\otimes\mathcal O_U&\longrightarrow E^\vee,\\
          x&\longmapsto (M_i(x)u_i)_i .
 \end{aligned}
$$
$u_i$ 为对应重言线。$C\subset U$ 取秩降的最大子式概形，$T\subset\mathbf P_U(E)$ 取对偶箭头 $\varphi$ 的射影核，按 390 的定义逐点形成。下面确认这是主册所需的一种真正射影模型，全程不用缩到某个自由开部。

## 一　不会有第二次跳跃

若某点 $u$ 有两枚独立核向量，则它们在 $\mathbf P(B^\vee)$ 中的射影连线全部属于 $\bigcap_i V(\det M_i)=S\sqcup P$，$P$ 有限。因而整条线在 $S$。但在 $\mathbf P(\operatorname{Sym}^2 A^\vee)$ 中，从两不同秩一对称式取一般和的秩恰为二，矛盾。故 $\varphi^\vee$ 的逐点核至多一维。

于是 $C$ 同构于关联概形
$$
             C'=\{(x,u): M_i(x)u_i=0\ (\forall i)\}
                      \subset\mathbf P(B^\vee)\times U .
$$
在开主元块取横纵消元便知，余下一列的各项同时是关联方程和最大子式理想的生成元。局部在每个 $u_i$ 取一枚非零坐标，得到每个 $\det M_i$ 在 $C'$ 上为零，故到 $\mathbf P(B^\vee)$ 的投影概形地经过 $S\sqcup P$。

在 $P$ 部分各 $M_i$ 都秩一。确实对一份 $x\notin S$，$M_i(x)=0$ 对参数至少两条件，见 W1775。余 $N-1$ 行的判别式各给一条件，独立相加超过底维数。故一般选择没有这样的点。此部分约化后只剩有限个点。

## 二　约化后恰为原簇的平滑改动

在 $S$ 上，$M_i(x)$ 是 $(a_i(x),b_i(x))$ 的外积，故 $C'|_S$ 的约化是
$$
       \widehat S=\{(x,u):a_i(x)u_{i1}+b_i(x)u_{i2}=0\ (\forall i)\}.
$$
这里在 $a_i=b_i=0$ 处两种方程确实都保留整根射影直线。因此所说等式先在闭点上成立，再由下面的光滑性成立于约化概形。原来最大子式概形可能有幂零，未将它当作已光滑。

置 $Z_i=V_S(a_i,b_i)$，按一般性可要求各有限交 $Z_I=\bigcap_{i\in I} Z_i$ 同时空或光滑且有预期余维 $2|I|$。确实这是有限多份无基点线性系的 Bertini 要求。用各活动行的两份独立参数作平展坐标，方程逐一是两维原点的普通吹起，未活动行的坐标则唯一。故 $\widehat S$ 为每个 $Z_i$ 逐个取严格变换后吹起的光滑射影簇，任意次序均可。

## 三　全部相加项

用 $r=N-1$，$Z_\varnothing=S$。由 [390](./rankjump-chow.md)、[391](./rankjump-betti.md) 及逐次余维二吹起，
$$
 \begin{aligned}
 \mathrm{CH}_k(T)\simeq{}&
        \bigoplus_{j=0}^{r-1}\mathrm{CH}_{k-j}(U)\\
        &\oplus\ \mathrm{CH}_{k-r}(P_{\rm red})\
        \oplus\ \bigoplus_{I\subseteq[N]}
                        \mathrm{CH}_{k-r-|I|}(Z_I).
 \end{aligned}
$$
各 $Z_i$ 的严格变换正是按先前各 $Z_j\cap Z_i$ 作了同样的吹起，故子集项各一次。整同调亦同，移位加倍，有理时逐项加对应 Tate 扭，所有实际循环像按同表分裂。这里使用光滑中心整吹起公式，亦可按 [平行独审三第一节](../JetCriteria/tangent-motive-III.zh.md) 的余交推导。特别任一 $S$ 的霍奇方向都从位移仅为 $N-1$ 的一项进入该空间。

在 $U$ 外除去 $C$ 的开部是秩 $N-1$ 丛的射影化，故 $T$ 是有理的。确切地，该开部稠密，因其维数为 $2N-2$，而闭补集至多 $d+N-1<2N-2$。$T$ 由 $N+1$ 条方程在维数 $3N-1$ 的光滑射影丛内切出，故没有小维度分量，正则列与泛光滑也说明它本身整。闭补集余维至少 $N-1-d$，可以预先任意提高。
