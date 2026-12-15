# U24：独立投影迫两个非对角系数越过四谱阈值

**范围。** 在 [U16](U16-four-node-projection.md) 的独立投影假设下，本篇证明两个非对角格必须都满足 $\ell>h$，并且
$$
 \min(\ell_{11},\ell_{22})<t_4
 \quad\text{或}\quad
 \min(\ell_{11},\ell_{22})>h .
$$
其中 $t_4$ 是最大的全局 Euler 谱值，$h>t_4$ 是 U16 的四谱插值系数。核心是一个独立的四节点差商夹逼。不预设两对的相对位置；尚未排除以上两种余支，也不讨论投影退化支。经典证明，未 Lean。

## 1. 四个正节点的严格夹逼

取 $0<t_1<t_2<t_3<t_4$，$\kappa>2$，写 $D_n(\lambda;t)=\det(t_j^{\lambda_i})$；无节点参数的 $D_4$ 都在这四点上计算。沿用 U16，
$$
 \mathcal D(q)=D_4(-\kappa,0,1,q),\qquad
 h=\frac{\mathcal D(\kappa+1)}{\mathcal D(\kappa)},\quad
 j=\frac{\mathcal D(\kappa+2)}{\mathcal D(\kappa)},\quad
 r=\frac{D_4(0,1,\kappa,\kappa+2)}{D_4(0,1,\kappa,\kappa+1)}.
$$
证明
$$
 h>t_4,\qquad
 H_-:=\frac{j-t_4 h}{h-t_4}
 <
 \frac{D_3(0,1,\kappa+2;t_1,t_2,t_3)}{D_3(0,1,\kappa+1;t_1,t_2,t_3)}
 <\frac r2 .
\tag{1}
$$

令 $f(t)=t^{-\kappa}$，记 $[ijk]$、$[ij]$ 为对应节点上的差商。对任意 $g$，把
$D_4(-\kappa,0,1,(t-t_4)g)$ 的末行理解为函数值。沿末行展开，结果成比例于
$$
 [23]g-\eta[12]g,\qquad \eta=\frac{[234]f}{[124]f},
\tag{2}
$$
比例因子为正。确实第四项消失，另三项消去常数，第三项系数正，而第一、三项系数之比为
$\eta(t_3-t_2)/(t_2-t_1)$，由三阶子式的 Vandermonde 因子直接得出。

有 $0<\eta<t_1/t_3$。因 $[ijk]t^{-1}=1/(t_i t_j t_k)$，只需
$$
 [234]f [124]t^{-1}<[124]f [234]t^{-1}.
$$
这正由 $D_4(-\kappa,-1,0,1)>0$ 得到。具体地，分别从 $f,t^{-1}$ 减去通过点 $2,4$ 的仿射插值，所得余差在点 $i=1,3$ 为 $(t_i-t_2)(t_i-t_4)[i24]$ 作用在相应函数；沿两列展开即给该符号。

由 (2) 对 $g=t^\kappa$ 得 $\mathcal D(\kappa+1)-t_4\mathcal D(\kappa)>0$，因为 $[23]t^\kappa>[12]t^\kappa>0$ 且 $\eta<1$。并有
$$
 H_-=
 \frac{[23]t^{\kappa+1}-\eta[12]t^{\kappa+1}}
 {[23]t^\kappa-\eta[12]t^\kappa}.
$$
此比随 $\eta\in(0,1)$ 严格增加，因为 $[ij]t^{\kappa+1}/[ij]t^\kappa=L_\kappa(t_j,t_i)$ 随两端点严格增加。故代入 $t_1/t_3$ 得严格上界。此时 (2) 消去 $1,t^{-1}$，所得比即
$D_3(-1,0,\kappa+1)/D_3(-1,0,\kappa)$（在前三个点）。全体指数加一，不改比值，得到 (1) 的第一重夹逼。

对 $r$ 的两个四阶行列式，把所有指数**减去 $\kappa$**，交换行使常数行在最前。各列从右至左减去前列，展开常数行。余下三行的指数分别是 $-\kappa,1-\kappa$ 和 $2$（分母是 $1$），差列按 $\log t$ 积分。因此 $r/2$ 是
$$
 \frac{D_3(-\kappa,1-\kappa,2;s_1,s_2,s_3)}
      {D_3(-\kappa,1-\kappa,1;s_1,s_2,s_3)}
 =
 \frac{D_3(0,1,\kappa+2;s_1,s_2,s_3)}
      {D_3(0,1,\kappa+1;s_1,s_2,s_3)}
$$
在 $t_i<s_i<t_{i+1}$ 上的严格正权平均；权为分母按 $\prod_i d\log s_i$ 的归一化，最后一个指数求导产生的因子正是 $2$。由 [U22](U22-single-branch-exclusion.md) §4 的三点单调性（这里指数为 $\kappa+1$），每项都严格大于前三点的对应比，得到 (1) 最后一个严格不等式。

## 2. 两对不能同时低于 $h$

以下取 U16 的实际四个全局谱点 $t_i$。写
$$
 \ell=\begin{pmatrix}a&b\\ c_1&d\end{pmatrix},\quad
 \tau=\begin{pmatrix}A&B\\ C_0&D\end{pmatrix},\qquad
 e=\sqrt{h^2-j}>0.
$$
独立投影下，U16 (7)、(9) 给
$$
 (h-a)(h-d)=(h-b)(h-c_1)=e^2,\qquad
 a+d>r,\qquad b+c_1>r .
\tag{3}
$$
所以每对严格同处于 $h$ 的一侧。若任一对 $\xi,\zeta$ 都在 $h$ 以下，则
$$
 r<\xi+\zeta\le2(h-e),
$$
其中用算术几何平均。由 (1) 得 $h-H_->e$。又
$$
 e^2=(h-t_4)(h-H_-),
$$
所以 $h-t_4<e$。因此每个低对都满足
$$
 \min(\xi,\zeta)\le h-e<t_4 .
\tag{4}
$$

若两对都低，在不同颜色各选一个 $\ell<t_4$ 的格。二者共享一行或一列。以共享列 $j$ 为例，两个左边际的直和是 $\Theta_L$ 加一个正半定阵：由 U18 (1) 的直接块乘公式应用于恒等函数（只用共同对角核，不需 U18 的退化假设），差为
$$
 k\begin{pmatrix}
 P_1^{-T} R P_1^{-1}&-P_1^{-T} P_2^{-1}\\
 -P_2^{-T} P_1^{-1}&P_2^{-T} R^{-1}P_2^{-1}
 \end{pmatrix}\succeq0,\qquad R=D_{2j}D_{1j}^{-1}\succ0 .
$$
右侧共享行同理，权为正对角阵。故两格最大的 Euler 谱值至少一个不小于 $t_4$。可是单格 $\ell=L_\kappa(\alpha,\beta)>\alpha$，与所选两格同时 $\ell<t_4$ 矛盾。

## 3. 对角对高而非对角对低也不可能

最后设 $a,d>h>b,c_1$。由于 $g_\mathcal D<g_\mathcal O$ 对任一相邻格成立，[U11](U11-double-resonance.md) §1 的单格形状比较说明 $\ell_\mathcal D-\tau_\mathcal D<\ell_\mathcal O-\tau_\mathcal O$。确实固定 $g$ 时 $\ell$ 随形状比严格增加而 $\ell-\tau$ 严格下降，故这里对角格的形状比必须更大。因此
$$
 A-B>a-b,\quad A-C_0>a-c_1,\quad
 D-C_0>d-c_1,\quad D-B>d-b .
$$
置
$$
 U=\operatorname{diag}(a-b,d-c_1),\quad V=\operatorname{diag}(a-c_1,d-b),\quad
 G=\begin{pmatrix}A&-B\\-C_0&D\end{pmatrix}.
$$
$G$ 行和、列和严格超过 $U,V$ 的相应对角元，故 $AD>BC_0$，$G^{-1}$ 逐项正。记 $\mathbf 1=(1,1)^T$，则
$$
 R=V^{1/2}G^{-1}U^{1/2},\qquad
 R\sqrt U\mathbf1<\sqrt V\mathbf1,\quad
 R^T\sqrt V\mathbf1<\sqrt U\mathbf1
$$
逐项成立。于是 $R^T R\sqrt U\mathbf1<\sqrt U\mathbf1$，正向量加权的最大范数给出 $\|R\|_{\rm op}<1$。所以 $U^{-1/2} G V^{-1/2}$ 的两个奇异值均严格大于一。但 U10 的共振矩阵乘 $-1$ 再对前后两对各用 $\operatorname{diag}(1,-1)$ 合同，所得对角块为 $U,V$，交叉块为 $G$。其非零核要求上述缩放矩阵有奇异值一，矛盾。这一步本身对任何对角 $\ell$ 全部严格大于非对角 $\ell$ 的情形成立。

综上，独立投影的两个非对角格都必须满足 $\ell>h$。这里只是严格筛除，未把余下两种次序视为已解决。
