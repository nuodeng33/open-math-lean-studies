# 原簇方向刚性失败的精确门槛

记 $U_m\subset mD$ 如 129。$B$ 为光滑连通复射影簇。以下 **刚性** 指原簇上的实际丛 $P$ 满足 $\operatorname{Ext}^1_B(P,P)=0$。对 $B\times mD$ 上的实际丛 $F$，记
$$
        Z(F)=\{ y\in D:\operatorname{Ext}^1_B(F_y,F_y)\ne0\}.
$$
这是闭集。没有对 $F$ 的约化整类、秩或纤维陈数加限制。

**工作定理。**

* 若 $\operatorname{codim}_D Z(F)>r$，则 $j_p(F)\in A^p_\mathbb C(B)$。若读数为贝蒂有理，则它由原簇实际有理循环实现。
* 若 $H^1(B,\mathcal O_B)=0$，且 $e\in V$ 不在 $A^p_\mathbb C(B)$，其中 $V$ 如 129，则
$$
            \max_{j_p(F)=e}\operatorname{codim}_D Z(F)=r .
$$
  更精确地，任意指定 $\Lambda=\mathbf P^{r-1}\subset D$ 都能实现 $Z(F)=\Lambda$。
* 此门槛的上界用到了 $e$ **不在**复代数张成这一点。若 $\dim B=1$ 或每个读数本已代数，第二项没有相应的非代数输入。

## 1　沿任一刚性点的局部形状

令 $U=D\setminus Z(F)$。对 $y\in U$，$P=F_y$。因为 $H^1(B,\mathcal H om(P,F_y))=0$，恒等同构可以在 $U_m$ 中 $y$ 的某个开邻域上提升为 $P\boxtimes\mathcal O\to F$。具体令 $q:B\times U_m\to U_m$，取 $\mathcal H om(P,F)$ 的导出直像。它是完美复形且与导出换底相容。投影为光滑射影且原对象为丛，亦可用相对 Serre 消解后得到这些性质。局部以有限自由复形表示并在 $y$ 处约掉所有可逆项，此时剩余复形在 $y$ 取纤维后为零微分。它的一次项为零，故零次闭链均能提起。由 $q$ 适当并再缩小开部，得到所需同构。所有 $y$ 的型别相同，因为 $U$ 不可约。

## 2　非半单自同构群的过滤

更一般只假设 $F$ 在 $U_m$ 上有上述局部形状。写 $A=\operatorname{End}_B(P)$，$J$ 为其 Jacobson 根基。重叠上的过渡函数是 $A^\times$ 值的，因为 $B$ 适当，常丛的相对自同态即 $A\otimes\mathcal O_{U_m}$。对 $P$ 用
$$
                         P\supset JP\supset J^2P\supset\cdots\supset0.
$$
这些是相干子层，不假设在 $B$ 上为子丛。每个 $J^iP$ 为完美对象，因为 $B$ 光滑。由 $A$ 作用，过滤下降到 $F$，各项在 $U_m$ 上局部是这些完美对象的外拉回，故仍完美。分次只由 $A/J$ 的作用粘合。有限维复半单代数是矩阵代数的积，在固定分次上用矩阵单位取得相应的系数层。于是整类满足
$$
          [F|_{B\times U_m}]=\sum_\nu[C_\nu\boxtimes T_\nu]
                        \quad\text{于 }K_0(B\times U_m),
$$
其中 $C_\nu$ 为 $B$ 上固定的相干层，$T_\nu$ 为 $U_m$ 上实际丛。此处没有假设非约化底上任一幺幂扭束都平凡。

因此普通陈特征对应的分量，在开部上必属于
$$
        \operatorname{span}_\mathbb C\{\operatorname{ch}_p(C_\nu)\}
                          \otimes H^r(U,\Omega_Q^r|_U)^- .
$$
当 $\operatorname{codim}(D\setminus U)>r$ 时，129 的单射使全局读数也落在这些陈特征张成内。贝蒂有理时解有限有理方程即可。

## 3　达到等号并指定整个闭集

若 $H^1(\mathcal O_B)=0$ 且 $\dim B\ge2$，取很丰沛 $L$ 的充分高次幂作为 129 的固定嵌入，使 $H^1(B,L^j)=0$ 对每个整数 $j$ 成立。正次由 Serre 消失，负次由对偶及同一消失，零次用假设。于是那一页的实际丛在 $\Lambda$ 外每根纤维均为刚性的固定线丛表。故 $Z(F)\subseteq\Lambda$。第一项及 $e\notin A^p_\mathbb C(B)$ 强制它不能是 $\Lambda$ 的真闭子集，因为 $\Lambda$ 不可约。得 $Z(F)=\Lambda$。

这个等号并非空条件。可取两条非同源的、定义在代数数上的椭圆曲线的 Kummer K3 曲面 $S$。由吹起十六个二阶点再取对合商，上同调二次额外给十六个代数类，原积的 $(1,1)$ 维数为四，有理除子秩为二，故 $S$ 的 $(1,1)$ 里仍有非复代数张成方向。取 $B=S\times\mathbf P^{p-1}$ 并乘射影空间点类。落在 $V$ 中至少对二层成立，因为绝对微分有代数数模型给出的分裂，此时 $l=p$。这些实例不具备贝蒂有理性。
