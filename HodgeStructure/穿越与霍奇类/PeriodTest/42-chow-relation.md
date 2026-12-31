# 有序平面点的 Chow 乘法，首次关系在 $m$ 次后消失

此页独立于霍奇猜想。工作在复数上。设 $V$ 三维，$R_t=\operatorname{Sym}^t V$，$A_t=R_t^{\otimes m}$，$W=R_m$。把 $W$ 以完全对称极化嵌入 $A_1$。这给出 $A=\bigoplus A_t$ 上的 $\operatorname{Sym} W$ 模结构。参照 [Raicu–Sam–Weyman，问题 3.3 与定理 3.9](https://arxiv.org/pdf/2108.10910#page=7) 中的有序积模。其全部正则度为 $2(m-1)$，这里只求第零与第一次 Tor。

**手证结论。** 对 $m\ge3$，最小生成元次数至多 $m-1$，最小一次关系的总次数至多 $m$。换言之，
$$
 W A_t=A_{t+1}\quad (t\ge m-1),\qquad
 \wedge^2 W\otimes A_{p-1}\longrightarrow W\otimes A_p
        \longrightarrow A_{p+1}\longrightarrow0
   \quad (p\ge m)                                                 \tag{1}
$$
在后两处正合。可取任意 $\mathfrak S_m$ 等型分量，包括把 $A_t$ 换成 $\wedge^m R_t$。这没有证明坐标环的方程都在 $m$ 次生成，取不变部分所得模是正规化，通常需要附加生成元。$m=2$ 时三阶对称行列式关系不可删，正文的三槽步骤不能跳过。

## 1　把边界次数的所有缺口集中到一个槽

在 $P=\mathbb P(V^\vee)$ 上令 $M=\ker(V\otimes\mathcal O\to\mathcal O(1))$。对 $b\ge1$ 有
$$
 0\to\operatorname{Sym}^b M(t)\to R_b\otimes \mathcal O(t)
                 \to R_{b-1}\otimes\mathcal O(t+1)\to0.
$$
末箭头是收缩一槽。若 $t\ge b-1$，全局截面上满，正上同调消失。确实，按 Pieri 分解，两边的二行分量的最高权向量可写成
$[wx]^i w_1^{b-i}x_1^{t-i}$，其中 $[wx]=w_1x_2-w_2x_1$。收缩为 $x\cdot\partial_w$，对目标出现的每个分量 $i\le b-1$ 非零。$t=b-1$ 时没有核，$t=b$ 时核为 $\mathbf S_{b,b}V$。

在 $P^m$ 上记 $L=\mathcal O(1,\ldots,1)$，$N=\ker(W\otimes\mathcal O\to L)$。按槽 $1,\ldots,m$ 依次收缩，每步是满的向量丛映射。于是 $N$ 有滤过，首个子丛为 $B_1$，其后各商为
$$
 B_i=\operatorname{Sym}^{m+1-i}M_i\otimes\bigotimes_{j<i}\mathcal O_j(1).
$$
写 $N(t)=N\otimes L^t$。当 $t\ge m-1$，上述计算和 Künneth 使 $H^{>0}(N(t))=0$，给 (1) 第一式。

(1) 中间项的同调是 $H^0(N(p))$ 模去 Koszul 交换。$W H^0(N(p-1))$ 已经在这些交换内，因为 $\sum_i u_i a_i=0$ 时
$$
    \sum_i u_i\otimes w a_i=\sum_i(u_i\otimes w a_i-w\otimes u_i a_i).
$$
故只需研究 $H^1(N\otimes N(p-1))$ 对此商给出的满射，取自第二份 $N$ 的求值列。

置 $t=p-1$。若 $b=m+1-i\le t$，则
$$
                         H^1(B_i\otimes N(t))=0 .
$$
证明时对第二份 $N$ 另选顺序，将 $i$ 放在最后。不同槽的两份对称幂由前面的消失处理。共有槽只会出现
$\operatorname{Sym}^bM\otimes M(t)$，它按秩二分解为 $\operatorname{Sym}^{b+1}M(t)$ 和 $\operatorname{Sym}^{b-1}M(t-1)\otimes\det V$，高阶均消失。这证明 $p>m$ 时的正合。若 $p=m$，只余第一槽，因 $H^1(B_1\otimes N(t))$ 满到全部 $H^1(N\otimes N(t))$。由 $H^1(B_1(t))=0$ 和求值列的自然性，余下同调由
$$
  H^0(B_1(m))=\mathbf S_{m,m} V\otimes R_m^{\otimes(m-1)}
       \ \subset\ W\otimes A_m                                   \tag{2}
$$
生成。第一因子写成关于 $w,x$ 的多项式，$w$ 表示 $W$，$x$ 表示第一槽。

## 2　任取另一槽，两端之间的全部表示消失

把另一槽记为 $y$。对次数 $(m,t,t)$ 的三元组多项式记
$$
     C_t=\ker\big((x\cdot\partial_w)(y\cdot\partial_w)\big).
$$
$C_m$ 的元素乘其余 $m-2$ 槽任意 $m$ 次式都在 $H^0(N(m))$。而
$$
                    (R_2\cdot C_{m-1})\otimes R_m^{\otimes(m-2)}
                                                                    \tag{3}
$$
全部落入 $W H^0(N(m-1))$。这里 $R_2$ 按 $x,y$ 对称极化。确实，先把 $W$ 在其余 $m-2$ 槽收缩，按第 1 节每步满，得到 $W\otimes R_{m-1}^{\otimes(m-2)}\twoheadrightarrow R_2\otimes R_m^{\otimes(m-2)}$，再乘固定的 $C_{m-1}$。

在 (2) 中取前两因子 $\mathbf S_{m,m} V\otimes R_m$，按 Pieri 其无重数分量为 $\mathbf S_{2m-a,m,a} V$，$0\le a\le m$。记
$$
 T=\det(w,x,y),\quad B=[wx]y_1,\quad C=[wy]x_1,\quad
 C-B=w_1[xy],\qquad b=m-a .
$$
最高向量为 $T^a B^b$。要证对 $1\le a\le m-1$ 全部在 (3) 中，只须在 $R_2 C_{m-1}$ 找到非零的两种 $x,y$ 交换特征的同权最高向量。

先算 $C_m$ 的该权最高空间。它恰由 $T^a B^b,T^a C^b$ 张成。确实，向第三行加前两行的倍数保持最高向量不变，且第三行次数为 $a$，故必须提出 $T^a$。可以先过前两行的函数域，再由三个二阶小行列式无公共因子回到多项式环。余下式对每列次数为 $b$，第二行次数为 $b$。在 $w_1\ne0$ 上将第二行的 $w_2$ 消成零，逐单项式看即是 $B,C$ 的 $b$ 次齐次式 $P$。两次收缩为 $-T^a x_1y_1[xy]^2 P_{BC}$，故只有上述两项。

令
$$
     U_j=T^j(C^{m-j}-B^{m-j})/[xy]\quad(0\le j<m).
$$
这是多项式，属于 $C_{m-1}$，因为分母与 $w$ 无关，且分子被二次收缩杀掉。其权为 $(2m-j-1,m-1,j)$，是最高向量。令 $z_{ik}=(x_i y_k+x_k y_i)/2$，$f_1$ 将第 1 行索引变为 2，$f_2$ 将 2 变为 3，按导子作用。$e_1,e_2$ 为反方向导子。

第一种向量为
$$
           z_{12}U_a-b^{-1}z_{11} f_1 U_a .
$$
两枚 $e_i$ 均杀掉它。取 $x=(0,1,0), y=(1,0,0), w=(1,0,1)$ 可见非零，交换特征为 $(-1)^a$。

第二种向量取 $v=U_{a-1}$，$\ell=b+1,\ r=b$ 是其相邻权差，$s=\ell+r+1$。取
$$
 \begin{split}
 Z={}&z_{23}v+A z_{13} f_1v+B' z_{22} f_2v\\
    &+z_{12}(C' f_1 f_2+D' f_2 f_1)v
          +z_{11}(E f_1^2 f_2+ H f_1 f_2 f_1)v,\\
 A={}&-1/\ell,\quad B'=-1/r,\quad C'=(r+2)/(rs),\\
 D'={}&(1-\ell)/(\ell s),\quad E=-(r+1)/(\ell r s),
                          \quad H=1/(\ell s).
 \end{split}                                                       \tag{4}
$$
下标导子乘积从右向左作用。逐项用 $[e_i,f_j]=\delta_{ij}h_i$，$e_1$ 消去的四项系数为
$$
 1+\ell A,\quad 2B'+(\ell+1)C'+\ell D',\quad
 C'+2\ell E+\ell H,\quad D'+(\ell-1)H .
$$
$e_2$ 消去的三项系数为
$$
             1+rB',\quad A+rC'+(r+1)D',\quad r E+(r+1)H .
$$
代入全零。在上述同一取值处只有 $z_{12}$ 项留下。此处 $f_2 f_1 v=0$，因为在 $x,y$ 固定为上述点时 $f_1 v$ 对任意 $w$ 都为零，用到了 $b+1\ge2$。而 $f_1 f_2v=f_2 f_1v-f_{31}v$，此时 $f_{31}$ 为 $w_3\partial_{w_1}$，结果非零。故 $Z$ 非零，其交换特征为 $(-1)^{a-1}$。两向量张成整个最高空间，证明中间各分量已被消去。

## 3　三槽相容性消去标量

若 (1) 在 $p=m$ 有非零同调，取其一枚非零对偶向量并拉到 (2)。用 $\mathbf S_{m,m} V=\det(V)^m\otimes R_m^\vee$，固定体积元后，所得非零泛函可写成多项式
$$
      \Phi(z,u_2,\ldots,u_m),\qquad z\in V^\vee,\quad u_i\in V ,
$$
每组次数 $m$，分别对第一因子中 $z^m$ 及余下 $u_i^m$ 求值。令 $q_i=z(u_i)$，$D_i=\partial_z\cdot\partial_{u_i}$。第 2 节对每个 $i$ 说明，在这两组变量中只余完全无迹与标量分量。具体说，$a=0$ 分量经去掉行列式扭转后最高权为 $(m,0,-m)$，其对偶有同一最高权，下降两组次数到 $m-1$ 的收缩 $D_i$ 在该分量为零。$a=m$ 的标量由 $q_i^m$ 张成。因此
$$
         D_i\Phi=q_i^{m-1} C_i((u_k)_{k\ne i}) .
$$
对 $i\ne j$ 用 $D_iD_j=D_jD_i$ 得
$$
     q_i^{m-2} (u_i\cdot\partial_{u_j}) C_i
           =q_j^{m-2}(u_j\cdot\partial_{u_i}) C_j .
$$
给定一般线性无关的 $u_i,u_j$，两份 $z$ 的幂不成比例，因为 $m\ge3$。两系数均零。$C_i$ 与 $u_i$ 无关，故对 $u_j$ 每个偏导都为零，次数 $m>0$ 迫使 $C_i=0$。所以所有 $D_i\Phi=0$。

## 4　二元限制消去完全无迹部分

任取 $z\ne0$，令 $U=\ker z\subset V$。第一因子 $z^m$ 在 (2) 中正是 $U$ 的两个基向量给出的二元括号 $[wx]_U^m$，差一非零标量。若所有 $u_i\in U$，这一核元已来自纯二元的 Koszul 复形。二元时 $A$ 是 $\operatorname{Sym}(\operatorname{Sym}^m U)$ 上自由模。可直接看 $(\mathbb P^1)^m\to\mathbb P^m$ 是有限满射，故这 $m+1$ 份一次式是有序积截面环的一组参数。截面环 Cohen–Macaulay，由 Künneth，所有整扭转都没有中间上同调，且这是完整截面环。参数为正则列，Koszul 正合。亦可用上述文献第 3 节的二元情形。因而 $\Phi$ 在 $q_2=\cdots=q_m=0$ 上消失。

在 $\mathbb P(V^\vee)$ 上这些 $q_i$ 对其余仿射变量是独立的线性条件，逐点定义一个向量子丛。Koszul 解消取各 $u_i$ 次数 $m$ 及 $z$ 的扭转 $m$，第 $k$ 项是 $\mathcal O(m-k)$ 的直和，$0\le k\le m-1$。全无正上同调。故 $\Phi=\sum q_i\Phi_i$ 在普通多项式环内成立，未假设仿射顶点处理后仍自动饱和。取单项式正交且平方范数为多重阶乘的 Hermite 内积，乘 $q_i$ 的伴随恰为 $D_i$。于是 $\|\Phi\|^2=0$，矛盾。证毕。

这里的三槽消元和二元限制都可独立复核。未把上述代数几何和表示论论证列作 Lean 核验，未作优先权主张。
