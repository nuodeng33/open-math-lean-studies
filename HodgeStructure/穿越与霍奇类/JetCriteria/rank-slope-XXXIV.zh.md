# 七层已够，直接从七阶矩阵的核曲线读回任一允许方向

**工作手证。** 以下只用 [XXXIII](./rank-slope-XXXIII.zh.md) 的矩阵和 normal/general/170、172 的相对读数方法，不要求十四层输入。对任意允许方向 $e\in V_X$，取 $X[w]/w^7$ 上实际丛 $P$ 及 $M^8=0$ 使
$$
                           C_p(P,M)=-we .                           \tag{1}
$$
存在性用 W1339 的严格超过临界格。仅为检测第一个系数可让其它分量为零，本文采用这个选择。

设 $A$ 有两条前移链，长二及五。用 normal/general/157 的具体矩阵
$$
\begin{aligned}
 A&=E_{21}+E_{43}+E_{54}+E_{65}+E_{76},\\
 v&=E_{12}+E_{27}+E_{42}+E_{67},\\
 B&=-E_{13}+E_{21}-E_{24}+E_{43}+E_{54}-E_{61}+E_{65}-E_{72}+E_{76},\\
 d&=E_{31}-E_{41}+E_{42}-E_{52},\\
 g&=E_{12}-E_{15}-E_{26}+E_{27}-E_{31}+E_{41}-E_{45}+E_{52}-E_{56}.
\end{aligned}
$$
写
$$
   W=\begin{pmatrix}A&0\\v&A\end{pmatrix},\quad
   D=\begin{pmatrix}d&B\\0&g\end{pmatrix},\quad
   A_x=A+x[g,A].
$$
逐项有 $W^7=0,\ d^2=0,\ vd=0,\ [d,A]=-Bv,\ BA=AB,\ [g,A]=vB,\ \operatorname{tr}(DW)=-1$。

## 一　不经过最初的箭头补长

重复 XXXIII 第一节，所有作用均在七层内。若下标写成 $T$，用 $\mathcal P(T)$ 表示将 $P$ 的 $w$ 作用取为 $T$ 的张量丛。取 $x=s\tau$，则
$$
   0\to(\mathbb C[s,\tau]^7,A_x)
     \xrightarrow{\binom{x(1+xd)B}{1}}
       (\mathbb C[s,\tau]^{14},W)
     \xrightarrow{(1-xd,\,-xB)}
       (\mathbb C[s,\tau]^7,A)\to0
$$
是短正合列。由此张 $P$ 并取 $\tau-1\otimes M$ 的余核，得到
$$
 0\longrightarrow\mathcal H_s\longrightarrow\mathcal P(W)[s]
       \xrightarrow{\ell_s=(1,0)-sM(A)(d,B)}
                  \mathcal P(A)[s]\longrightarrow0.                \tag{2}
$$
这里
$$
       \mathcal H_s=
         \operatorname{coker}(\tau-1\otimes M
                                     \ \text{作用在}\ \mathcal P(A_{s\tau}))
$$
沿 $\tau$ 推前。此项是丛，不仅是相干层，因 (2) 另外两项为常值丛。$\mathcal H_0=\mathcal P(A)=P_2\oplus P_5$。

在 $D_0=(s^2=0)$ 上，$1+s\tau g$ 提供 $A\to A_{s\tau}$ 的模同构，故给 $\mathcal H_s$ 一份常值识别。将 $\mathcal H_s$ 于无穷处延为一份完美对象，取 normal/general/170 的相对读数，边界为 $\partial$。则对每个杀掉余维 $p$ 复代数类的复泛函 $\lambda$，
$$
     \Theta(\overline{\mathcal H},\mathcal H_0,\mathrm{id}_{D_0})
                         =\pm\partial(\lambda(e)\,ds).             \tag{3}
$$
相对于其它延拓的差只在无穷点，由局部化和 $\lambda$ 的条件消去。这里 $\mathrm{id}_{D_0}$ 指所选识别。

## 二　两份丛列的闭路及其适配基

证明 (3)。先在 $\mathbf P^1$ 上以
$$
      [\,\mathcal P(W)\boxtimes\mathcal O
          \xrightarrow{\ell_s}\mathcal P(A)\boxtimes\mathcal O(1)\,]
$$
作延拓，第一项处于零次。以零点仿射图为 $D_0$ 上的固定标架。扣常值外积两项，其读数为零。与 (2) 在零点的列比较，余下恰是两条短正合丛列加性同伦之差的连接像。具体在 $D_0$ 上将 (2) 左端以上述识别写成 $\mathcal P(A)$，中右两项原为常值，再与零点的常值列比较。它们的共同项及识别就是相对三角的三个顶点。

取一份光滑 $w$ 线性平凡化 $P\simeq P_1[w]/w^7$。按商、核的次序排列 $\mathcal P(W)$ 的两个块。取光滑基变换
$$
                         H_s=1+sM(W)D .                             \tag{4}
$$
第一块列经 $\ell_s$ 变成恒等，因为 $M(W)$ 首行块为 $(M(A),0)$。第二块列恰为所选核包含。事实上共轭后核提升为
$$
      \binom{x(1+xd)B}{1}(1+xg)
                     =\binom0{1}+s\tau\binom B g \pmod {s^2}.
$$
在中项按 $\tau=M(W)$ 取余核，正给 (4) 的第二列。这里不能先把 $M(W)$ 的左下块删掉。

按 normal/general/172 第三节的两节点 Rees 粘合，比较 (2) 与常值列。两份在零节点的分次粘合均不变，中节点的粘合导数除符号外恰是 $M(W)D$。取 $P_1$ 上 Chern 联络的 $(1,0)$ 部分重复到所有槽位，令 $F(w)$ 是 $P$ 沿 $X$ 的 Atiyah 代表。在 $s=0$ 时该联络在两节点严格相容。两张分量内部变化只在严格块下三角部分，因为两端的丛在 $D_0$ 上已固定；乘以块下三角的曲率幂后迹为零。按正规化序列，闭路普通读数的 $ds$ 分量于是为
$$
 \begin{aligned}
   \frac{\pm1}{p!}\operatorname{Tr}\big(M(W)D F(W)^p\big)
     &=\pm\sum_{i=0}^6
                 \operatorname{tr}(DW^i)\,[w^i] C_p(P,M)\\
     &=\pm e .
 \end{aligned}
$$
第一步把 $D$ 循环移至最前，$M$ 的系数矩阵与 $F$ 的系数矩阵只在取迹时作循环移动。第二步用 (1)。由此得 (3)。

这个检验只在 $w^7=0$ 上取输入，$M^8=0$ 在每个 $X$ 上都够。下一页将用一张固定的七阶矩阵喷射空间承载这条曲线。
