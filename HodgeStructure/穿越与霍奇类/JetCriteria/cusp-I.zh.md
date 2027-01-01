# 尖点整核（一）固定到代数数的全部类

**工作手证，待复核。** 接主册 W1398–1399。用 $k=\overline{\mathbb Q}\subset\mathbb C$，$X_0$ 为 $k$ 上光滑射影簇，$X=X_{0,\mathbb C}$。取有限集 $\Lambda\subset k^\times$，可空。记
$$
 B_F=F[t,(1+\lambda t)^{-1}:\lambda\in\Lambda],\qquad
 A_F=F+t^2 B_F,\qquad U_F=\operatorname{Spec}B_F,\quad T_F=\operatorname{Spec}A_F .
$$
$F$ 暂取 $k$ 或 $\mathbb C$。令 $X_F=X_{0,F}$，
$$
 \begin{aligned}
  D_F&=\ker[K_0(X_F\times T_F)\to K_0(X_F\times U_F)],\\
  C_F&=\ker[D_F\to HN_0(X_F\times T_F/\mathbb Q)],\\
  V_F&=HH_0(X_F/k),\qquad \Gamma_F=\operatorname{ch}_{HH}K_0(X_F).
 \end{aligned}
$$
积均在 $F$ 上取。为突出绝对底，$V_\mathbb C$ 即 W1398 的 $V$，含有来自 $\mathbb C/k$ 的所有微分，不能先忘到复数底。对 $G=\operatorname{Aut}(\mathbb C/k)$ 的自然作用有
$$
   \boxed{\quad D_\mathbb C^G=D_k,\qquad
           C_\mathbb C^G=C_k=V_k/\sum_{\lambda\in\Lambda}\lambda\Gamma_k .\quad}       \tag{1}
$$
等式由扩域诱导的同构解释，没有把不动点与任意商交换。

## 一　一个不依赖线性的下降原则

设 $F\subset\Omega$ 是两个代数闭域，$\operatorname{trdeg}_F\Omega$ 无限。设 $\mathcal P$ 是从交换 $F$ 代数到集合的协变函子，与滤过余极限相容。则
$$
                \mathcal P(F)\ \longrightarrow\
                   \mathcal P(\Omega)^{\operatorname{Aut}(\Omega/F)}
                                                                    \tag{2}
$$
为双射。

单射直接。两份从 $F$ 来的元素若相等于 $\Omega$，已在 $\Omega$ 内某份有限生成 $F$ 子代数上相等。向一枚 $F$ 闭点取值即可。

给定右边元素，选有限生成整 $F$ 代数 $B\subset\Omega$ 及原像 $z\in\mathcal P(B)$，记 $K=\operatorname{Frac}B$。取 $\tau\in\operatorname{Aut}(\Omega/F)$ 使 $K,\tau K$ 在 $F$ 上独立。具体取超越基，将生成 $K$ 所需的有限份超越基方向置换到一批全新者，再延到代数闭包。因 $F$ 代数闭，$B\otimes_F\tau B$ 整，其向 $\Omega$ 的映射给出两个独立模型的全部超越次数，故单射。

两份经 $B,\tau B$ 送到 $\mathcal P(\Omega)$ 的元素因固定假设而相等。故存在一份含两份代数的有限生成 $F$ 子代数 $R\subset\Omega$，使相等在 $\mathcal P(R)$ 上已成立。看有限型占优态射
$$
       \operatorname{Spec}(R\otimes_B K)\longrightarrow
                        \operatorname{Spec}(K\otimes_F\tau B).
$$
其像含稠密开部。来自 $\operatorname{Spec}(\tau B)$ 的 $F$ 点在右边仍稠密。确实任一非零函数只用有限多个 $K$ 系数，用其 $F$ 线性张成的一组基展开，至少一枚 $F$ 系数函数非零。故可取这种点落在像中。取上方一枚闭点，其剩余域为 $K$ 的有限扩张，可固定 $K$ 嵌到 $\Omega$。由此得到 $R\to\Omega$，在 $B$ 上恒为原包含，在 $\tau B$ 上落入 $F$。将那份等式沿它取值，左边仍给原元素，右边来自 $\mathcal P(F)$，故满射。这一步只须专门化另一份共轭副本。

## 二　应用到整类与双核

对一份固定拟射影 $F$ 概形 $Z$，$R\mapsto K_0(Z_R)$ 满足 (2) 的连续性。可用完美复形，亦可直接用向量丛，后者因有丰沛线丛给出同一 $K_0$。一份丛、有限多份同构及正合列都只用有限呈示的数据，可在有限仿射覆盖上将过渡矩阵、逆及局部分裂一同下降。相等只用有限条加法关系。因此有限多个这类函子的核、像与余核也满足 (2)。这给 (1) 关于 $D$ 的断言。

对 $C$，直接对下列函子应用 (2)。
$$
      R\longmapsto HH_0(X_{0,R}/k)\Big/
           \sum_{\lambda\in\Lambda}\lambda\operatorname{ch}_{HH}K_0(X_{0,R}) .
$$
$HH$ 通过有限仿射图与交的混合复形计算，仿射环的 Hochschild 链由有限张量幂构成。故普通 $HH_0$ 与所用余极限交换，像与商也交换。W1398 在 $k$ 与 $\mathbb C$ 两端均成立，证明逐字相同。其商识别对 $k\subset\mathbb C$ 以及域自同构自然，因所用参数 $t$、$dt$、点的标记和相对连接均先定义在 $k$ 上。得到 (1)。本处没有使用整个负循环复形与无限扩域张量可交换。

还有一个独立检验。先在 $D$ 内下降。从 $HN(X_0\times T_k/k)$ 先扩到绝对理论，再忘到 $HN(X\times T_\mathbb C/\mathbb C)$，该复合在同调单射。确实在混合复形上，后者按同一仿射覆盖就是前者的复系数扩张。取任一 $k$ 线性映射 $\mathbb C\to k$ 保持一，逐项取系数得到混合复形的收回，因而在负循环上也有收回。所以已下降的整类若在绝对负循环中消失，在 $k$ 上就已消失。

同样的证明也给任意中间代数闭域 $F\supset k$ 的相应公式，只需 $X,\Lambda$ 有 $F$ 模型且 $\mathbb C/F$ 超越次数无限。此时 $V_F$ 仍要以 $k$ 为微分底。下一页计算有限秩格时须取 $F=k$，不能直接把带有基域微分的固定部分也当作有限秩的格。
