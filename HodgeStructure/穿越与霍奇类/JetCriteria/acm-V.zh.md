# 二次截面的局部读回 V　所有辅助维数的正向构造与精确支撑层级

沿用 [III](./acm-III.zh.md) 的 $Q=Q^{2r}$、$D$、$m\ge3$，$X$ 光滑连通复射影，$s=\dim X$。本页给 [IV](./acm-IV.zh.md) 的反向，用一份**实际向量丛**，不要求先取张成。其输入是已经代数的方向。本页还把“有好点”扩展为对局部有限层结构的检验。

## 一　不用自旋丛分类的几何模型

令 $V=E\oplus E^\vee$，$\dim E=r+1$，$Q=\{q=0\}\subset\mathbf P(V)$，$q(e+\lambda)=\lambda(e)$。偶、奇外幂和 $S_\pm=\wedge^\pm E$ 的维数均为 $2^r$。取
$$
                     c(e+\lambda)=e\wedge+\iota_\lambda .
$$
它交换两份奇偶空间，平方为 $q$。取 $Q$ 上实际子丛
$$
  A_\pm=\operatorname{im}\big(\mathcal O_Q(-1)\otimes S_\mp
                                  \xrightarrow{c}\mathcal O_Q\otimes S_\pm\big).
$$
在非零零向量 $v$ 上，取非正交 $v'$ 并归一使 $c(v)c(v')+c(v')c(v)=1$，故像等于核。各奇偶的秩为 $2^{r-1}$。可由零向量的正交补中取非等向向量，Clifford 乘法给两份核的同构，再用像与核互补。故有
$$
          0\to A_\pm\to\mathcal O_Q^{2^r}\to A_\mp(1)\to0.               \tag{1}
$$
若 $D$ 是正交于固定非等向向量 $v_0$ 的截面，$c(v_0)$ 给 $A_+|_D\simeq A_-|_D=:A_D$。它还在整个 $Q$ 上交换两份丛与它们经反射的拉回。

考察极大平面 $\Pi=\mathbf P(E)$。在此
$$
           A_\pm|_\Pi=\mathcal O_\Pi(-1)\otimes
                    \wedge^\mp\big(E/\mathcal O_\Pi(-1)\big).
$$
设 $H=c_1(\mathcal O_\Pi(1))$，则
$$
      \big(\mathrm{ch}_r(A_+-A_-)\big)|_\Pi
                  =-(-1)^r c_r(E/\mathcal O_\Pi(-1))
                  =-(-1)^r H^r .
$$
因此反号中间读数非零，因 $\eta|_\Pi$ 积分为 $(-1)^r$ 或其相反数，得 $\mathrm{ch}_r(A_+-A_-)=\pm\eta$。以后交换记号使其为正。除中次外二者的普通陈特征相等。特别
$$
     G_\pm=A_\pm\oplus A_\pm(1)
$$
在 $D$ 上的整类均为 $2^r$，反号读数分别为 $+1,-1$。$\mathcal O(1)$ 的一次类为反射不变，故此处扭转不改变所取反号权。

每条光滑平面二次曲线 $C\subset D$ 上，$A_D|_C$ 是平凡丛的子丛且没有非零截面。否则常向量被 $c(v)$ 对每个 $v\in C$ 杀掉，因 $C$ 张满的三维向量空间有非等向向量，矛盾。由 (1) 在 $C$ 上算次数，$A_D|_C=\mathcal O_{\mathbf P^1}(-1)^{2^{r-1}}$。所以 $G_\pm$ 均仅有 $\pm1$ 分裂，适用于**所有**这样的曲线。

## 二　实际丛和两个秩界

给 $e\in A^p(X)$，按 [I](./acm-I.zh.md) 第 1 节取 $X$ 上的秩 $2s$ 的 $B_+,B_-$，满足
$$
                   [B_+]+[B_-]=4s,\qquad
              \mathrm{ch}_p(B_\pm)=\pm q e,\quad q\in\mathbb Q^\times .
$$
于是下列两种要求分别由右边的丛达到。
$$
\begin{array}{c|c|c}
 \text{约化条件}&\text{在整个 }X\times Q\text{ 上取的丛}&\text{秩}\\\hline
 \text{只在每一纤维整类为秩}&B_+\boxtimes G_+& 2^{r+1}s\\
 \text{在 }X\times D\text{ 整类为秩}
 & B_+\boxtimes G_+\oplus B_-\boxtimes G_- &2^{r+2}s .
\end{array}
$$
读数分别为 $qe,2qe$，所取曲线全部 $L=0$。同一份丛同时给出所有 $m$。

## 三　不用全体好点的判据

取 $p\ge2$、$r=3$、$m=6$。任一贝蒂有理 $(p,p)$ 类 $e$ 代数，当且仅当存在 $X\times 6D$ 上一份秩 $32s$ 的实际丛，满足约化整类为秩、读数 $qe$ 对某个非零有理 $q$，并且
$$
 \operatorname{codim}_X\{x:\ \text{每条 }C\subset D
                 \text{ 的 }F|_{\{x\}\times C}\text{ 都有 }|b_i|\ge2\}
                    \ \ge\ p-1 .                                      \tag{2}
$$
这里 $C$ 是光滑平面二次曲线；大括号内指每条曲线至少有一枚这个范围的分裂次数。也可预先指定一条对所有点相同的曲线。必要性由前节，充分性用 [IV](./acm-IV.zh.md)。若仅要求各纤维整类正确，秩可改成 $16s$。在充分性方向可以放掉秩及纤维陈数，只要求每个好点上 ACM。

以 $p=21$、$s=42$ 为例，固定一张 $Q^6$ 的 $6D$ 就够，允许坏点集维数达到 22。整个约化整类版本所需秩上界为 $1344$；逐纤维版本为 $672$。这改动了原先要求全部闭点通过的检验，还未对极一般双平面给出满足该坏集上界的丛。

## 四　更局部的有限层检验

对 (2) 的充分性，还可只要求在 $U=X\setminus Z$ 上、$\operatorname{codim}_X Z\ge p-1$，有一批仿射开集使 $F$ 在每份开集与 $mD$ 的乘积上来自环境相干层，且这些环境层之间有相容的开邻域同构。为保证形式丛相容，只需在每个 $j\ge m$ 使
$$
   R^i\pi_{U,*}\big(\operatorname{End}(F|_{U\times D})(-j)\big)=0
                  \qquad(i=1,2),
$$
并让 $H^2(U,\pi_{U,*}\operatorname{End}(F|_{U\times D})(-j))=0$。这是 Leray 所需三个位置的精确充分条件，不要求每个点的零次群都为零。若这批消失直接核实，可省略前述局部环境输入，由延拓和第 1310 份代数化得到。(1)–(2) 中未要求这些更细的输入。

特别地，若一个大开集由两份仿射开集覆盖，它的相干层二次群自动为零。一般高维射影簇中余维至少二的开补未必有这样的覆盖，不可无条件使用这一简化。
