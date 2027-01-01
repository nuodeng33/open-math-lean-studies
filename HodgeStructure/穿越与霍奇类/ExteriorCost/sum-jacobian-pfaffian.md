# 有序典范除子的双线性检验。所有号由一枚 Pfaffian 确定

令 $S$ 为亏格 $g\ge1$ 的光滑连通复射影曲线。记
$$
     d=2g-2,\qquad q:S^d\to\operatorname{Sym}^d S,\qquad
         Z_S=q^*[|K_S|]\in\mathrm{CH}^{g-1}(S^d)_\mathbf Q.
$$
此处 $|K_S|$ 是整张完备典范线性系，作闭子簇，$q^*$ 是有限平坦拉回。$g=1$ 时空积约定为一点。

## 一　自交

有
$$
                      \int_{S^d} Z_S^2=d!(-1)^{g-1}.
\tag{1}
$$
确实在 $P=|K_S|=\mathbf P^{g-1}$ 上，典范族的普遍除子为 $\mathcal D\subset S\times P$，线丛 $K_S\boxtimes\mathcal O(1)$。由
$$
              0\to\mathcal O\to K_S\boxtimes\mathcal O(1)
                               \to\mathcal O_{\mathcal D}(\mathcal D)\to0
$$
沿 $P$ 推前，中间的切丛为 $T_{\mathrm{Sym}^d S}|_P$，因为一枚 Cartier 点除子的切向就是其法丛的截面。左侧的 Euler 列给 $T_P$，右侧余列为
$$
             0\to N_{P/\mathrm{Sym}^d S}\to H^1(S,\mathcal O)\otimes\mathcal O_P
                        \to H^1(S,K_S)\otimes\mathcal O_P(1)\to0 ,
$$
末箭头满由有限除子高次直像零。故法丛顶陈类积分为 $(-1)^{g-1}$，拉回再乘 $d!$。

## 二　各个 Künneth 槽的精确系数

设 $2u$ 个一次类 $v_1,\ldots,v_{2u}\in H^1(S,\mathbf Q)$，再取 $t$ 个一次点的类 $\eta\in H^2(S,\mathbf Q)$，$\int_S\eta=1$，并取 $t$ 个零次单位；其中 $u+t=g-1$。则
$$
 \boxed{\quad
  \int_{S^d} Z_S\,
         (v_1\boxtimes\cdots\boxtimes v_{2u}\boxtimes
                  \eta^{\boxtimes t}\boxtimes 1^{\boxtimes t})
       =t!(-1)^u\operatorname{Pf}
                   \left(\int_S v_i v_j\right)_{i,j\le2u}.
 \quad}
\tag{2}
$$
其他位置顺序用分次置换。Pfaffian 约定 $2$ 阶读右上元，零阶读一。

把被测外积按所有 $d!$ 个坐标置换相加，记为 $A$。各项给同一积分，因 $Z_S$ 不变。记 $P(v)=\sum_j\operatorname{pr}_j^*v$。$A$ 是把 $2u+t$ 个非单位逐个送入不同槽的全和乘 $t!$。用集合分拆的容斥展开该全和。即每个分块内先要求同槽，块间任意；块大小 $a$ 的系数 $(-1)^{a-1}(a-1)!$，可由同一集合上按循环分拆的置换符号之和核对。每一项于是为各块乘积的 $P$ 值相乘，重排奇字母时取符号。

三字以上或一点类与任何另一正次同槽均零。$P(v)$ 在 $v$ 一次时来自 Abel 映射，下降到对称积后在 $P$ 上为零。$P(\eta)$ 下降为含一枚指定点的除子类，在 $P$ 上为超平面类，因典范系无基点。故对 $P$ 积分仅余把一次字母两两配对的项。每一对容斥给负号，重排给相应的 Pfaffian 号，点全独立，超平面指数恰 $u+t=g-1$。将 $A$ 沿 $q$ 下降再与 $P$ 交，拉回的 $d!$ 与开始相加的 $d!$ 正好抵消，得 (2)。当 $g=1$ 两式均直接成立。

## 三　加入另一张曲线的全典范循环

取任意有限盖 $\nu:C\to S$，度数 $e$。设 $U\subset H^1(C)$ 为 $\nu^*H^1(S)$ 的正交补，$r=2(g(C)-g)$。给 $U$ 的一组基 $w_1,\ldots,w_r$。对任一 $z\in H^d(S^d)$，
$$
 \begin{aligned}
 \int_{C^{r+d}} Z_C\,
     \bigl((\boxtimes_{i=1}^r w_i)\boxtimes
                          (\nu^{\times d})^*z\bigr)
       &=(-1)^{r/2}e^{g-1}
          \operatorname{Pf}\left(\int_C w_i w_j\right)\\
       &\hspace{12mm}\cdot \int_{S^d} Z_S z .
 \end{aligned}
\tag{3}
$$
按 Künneth 只需取 $z$ 为 (2) 的输入。两部正交使 Pfaffian 分块相乘，第二块的每一对放大 $e$，每个点类亦放大 $e$。指数之和是固定的 $g-1$，单位的数目和相应阶乘不变，故得 (3)。

特别取 $z=Z_S$，由 (1) 和 $U$ 非退化知所得非零。此处没有把 $Z_S$ 只取某个 Künneth 投影；后面需要保留其全部代数支撑。
