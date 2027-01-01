# 用同一对核箭头同时修正全局平方和全部混合项

这里给出可反复使用的正向步骤。它允许非正交的有理曲线。旧解不必是 342 的星形，旧支撑之间可以有许多边。二次方程在整个导出范畴中按真实 Yoneda 乘积成立。先做核计算，下一页标定曲面的确切方向。

令 $S$ 为光滑射影 K3，$Q$ 为一份球面对象，即
$$
       \operatorname{Ext}^\bullet(Q,Q)=\mathbb C1\oplus\mathbb C e,
                   \qquad |e|=2 .
$$
取任意光滑射影辅助因子 $A$。以下只写曲面侧，各核可外乘 $\mathcal O_{\Delta_A}$。写
$$
     L(V)=Q\boxtimes V,\quad
     R(F)=Rp_{A*}(Q^\vee\otimes F),\quad P=LR .
$$
核约定输入在前，$P$ 的核 $K=Q^\vee\boxtimes Q$，恒等的核 $I=\mathcal O_\Delta$。$L$ 的右伴随为 $R$，左伴随为 $R[2]$，后者由相对 Serre 对偶。在核上有非零箭头
$$
                    \varepsilon:K\to I,\qquad
                    \eta:I\to K[2] .
$$
前者为求值，后者为左伴随单位。两处 Hom 均一维。第一处用对角拉回伴随，第二处用 $S^2$ 上 Serre 对偶或对角的非平凡拉回即得。

## 一　两个顺序给不同的二次核，常数必须同时对齐

记 $u=e^\vee\boxtimes1$，$v=1\boxtimes e$，输入上的对偶按预复合 $e$ 取号。它们是 $\operatorname{Ext}^2(K,K)$ 的一组基，由外积和球面条件直接得到。可将 $\eta$ 乘一枚非零常数使
$$
           \eta\varepsilon=u+v,\qquad
             \alpha=\varepsilon[2]\eta\in\operatorname{Ext}^2(I,I),
                       \qquad \alpha_Q=2e .                       \tag{1}
$$

把核作用在 $Q$（暂取辅助因子为点）。在
$$
                          P(Q)=Q\oplus Q[-2]
$$
上 $\varepsilon_Q=(1,e)$。写 $\eta_Q=(a e,b)^t$，目标按 $Q[2]\oplus Q$ 排列。它不为零，因为左伴随单位在 $Q$ 为零将经三角恒等式迫使 $R[2]\,(Q)=0$。有
$$
     (\eta\varepsilon)_Q=
       \begin{pmatrix}a e&0\\ b&b e\end{pmatrix},
       \quad u_Q=\begin{pmatrix}0&0\\1&0\end{pmatrix},
       \quad v_Q=\begin{pmatrix}e&0\\0&e\end{pmatrix}.
$$
右上为零用 $e^2=0$，输入预复合在 $1$ 上取 $e$，偶次数无负号。因左边必是后面两阵的线性组合，$a=b\ne0$，取共同归一即得 (1)。

## 二　反射操作

给任意 $h\in\mathrm{HH}^2(S)=\operatorname{Ext}^2(I,I)$，写 $h_Q=b e$。另取仅来自 $A$ 的二次核类 $h_A$，记 $o=h+h_A$。用 $oP$ 表输出上作用、$Po$ 表输入上作用。则
$$
                    oP-Po=b(v-u),\qquad \alpha P=2v .
$$
确实 $hP$ 在 $Q$ 这个输出因子上即 $b e$。$Ph$ 在输入对偶因子上取预复合 $b e$，由导出自然性，任一齐次 $a:Q\to F[j]$ 满足 $h_F[j]a=a[2]h_Q$。若只在对象上看等式，固定 $F$ 为点上对象时这正是 $R(F)$ 上的作用；对核级等式也可直接用 $\operatorname{Ext}^2(K,K)$ 的二维基，只检验在 $Q$ 上的矩阵已经单射。外乘后这两式保留，而 $h_A$ 的两个作用一致。

若给定任何一份 $F$ 及 $d:F\to F[1]$ 满足 $d[1]d=o_F$，则对
$$
                 F'=F\oplus P(F)[1],\qquad
                      o'=o-b\alpha
$$
有一份完整解。在通常未重新移位的箭头表示中取
$$
             d'=\begin{pmatrix}
                   d&\varepsilon_F\\
                   -b\eta_F&-P(d)
                \end{pmatrix}.                                     \tag{2}
$$
准确说右列两项均再移位 $[1]$，左列维持原式，目标两行分别为 $F[1]$ 与 $P(F)[2]$。两处异块为零用
$$
          d\varepsilon_F=\varepsilon_F[1]P(d),\qquad
                   \eta_F[1]d=P(d)[2]\eta_F ,
$$
这是次数零与次数二核箭头的自然性。第一对角块为 $o_F-b\alpha_F$。第二块去掉共同移位后由
$$
                 Po-b(u+v)=oP-2bv=(o-b\alpha)P
$$
给出。于是 $d'[1]d'=o'_{F'}$。若对移位对象的 Ext 一次箭头采用分次函子约定，(2) 的右下项正是移位所带的负号。

该步骤不删端点，不先假定邻接矩阵满足转置，也无需选任一旧箭头的平方根。更改的是**同一份环境二次类**。在 $Q$ 上新作用成为 $-b e$。因此它由已解的环境方向产生另一份全解，不能把两个方向视作已在同一对象上同时解出。
