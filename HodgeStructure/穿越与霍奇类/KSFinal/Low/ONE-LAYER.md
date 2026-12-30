# 允许读出前后使用共同端同态的一层检验

本页加强 [四槽左逆](RETRACTION.md)。固定实际标架族，只考虑共同四阶有理不变量。每条表达式路径允许读取一个给定四式一次，表达式之间允许有理线性相加。因此限制的是串行深度，不能把它解释成整张电路总共只调用一次。

设空间、$\chi,\rho,H,\mathcal F,B,L,K$ 同前。这里采用实际 $H$，即共同无穷小作用在矩阵上的交换子。写 $G_i$ 为作用在四槽每个系数指标上的生成元，因而
$$
 G_i\chi+\chi G_i^{\mathsf T}=0,\qquad
 H^{\mathsf T}=\{A\in\operatorname{End}_{\mathbb Q} W : [G_i,A]=0\ \forall i\}.
$$
令 $\omega_\lambda$ 为给定的共同不变有理交替四式。定义
$$
 \mathcal U=\mathcal F+
 \operatorname{span}_{\mathbb Q}\{P L_{\omega_\lambda} Q:P,Q\in\mathcal F\}
$$
以及
$$
 \mathcal V=B+
 \operatorname{span}_{\mathbb Q}
 \{\operatorname{Alt}((A_1\otimes A_2\otimes A_3\otimes A_4)\omega_\lambda):
       A_j\in H^{\mathsf T}\}.
$$
这里每个矩阵直接左乘相应的系数指标。对任意有理交替四式 $\eta$，
$$
 \boxed{L_\eta\in\mathcal U\quad\Longleftrightarrow\quad\eta\in\mathcal V.}
$$

## 逐槽恒等式

$K$ 是全部矩阵算子与全部四槽数组的有理线性同构。逆映射由算子在基 $E_{lk}\chi$ 上的值给出。对 $a,b,c,d\in H$ 定义 $M'(X)=aM(cXd)b$，直接展开矩阵单位即得
$$
 K_{M'}=(\rho(a)^{\mathsf T}\otimes b^{\mathsf T}\otimes
            \rho(d)^{\mathsf T}\otimes c^{\mathsf T})K_M .
$$
这里利用 $\chi a\chi^{-1}=\rho(a)^{\mathsf T}$。因此四个指标可独立使用 $H^{\mathsf T}$ 中的任意矩阵。另有
$$
 K_{\rho M}(i,j,k,l)=-K_M(j,i,k,l),\quad
 K_{M\rho}(i,j,k,l)=-K_M(i,j,l,k).
$$
写 $\tau(X)=\operatorname{tr}(X)I$。两边的迹操作分别为
$$
 \begin{aligned}
 K_{\tau M}(i,j,k,l)&=\chi_{ij}\sum_{a,b}(\chi^{-1})_{ab}K_M(b,a,k,l),\\
 K_{M\tau}(i,j,k,l)&=\chi_{kl}\sum_{a,b}(\chi^{-1})_{ab}K_M(i,j,b,a).
 \end{aligned}
$$
第一个公式用 $\operatorname{tr}(M(X))=\operatorname{tr}(\chi^{-1}\chi M(X))$。第二个使用 $\operatorname{tr}(E_{lk}\chi)=\chi_{kl}$ 以及 $I=\sum_{ab}(\chi^{-1})_{ab}E_{ab}\chi$。

## 含迹的项为何消失在商中

设 $T$ 满足共同四槽导子条件。左右乘和伴随按上面的逐槽恒等式保持这个条件。前两槽收缩的不变性可通过
$$
 \chi^{-1}G_i+G_i^{\mathsf T}\chi^{-1}=0
$$
直接验证。若 $M$ 是固定后两槽得到的前两槽矩阵，
$$
 \operatorname{tr}\left(\chi^{-1}(G_iM+M G_i^{\mathsf T})\right)=0.
$$
所以收缩后留下的两个指标是共同不变二阶张量。后两槽同理。迹操作于是使四槽张量成为两个共同不变二阶张量的乘积。以后的各个免费操作仍保持这种形式的线性张成。共同不变的二阶张量即使本身不交替，其反对称部分也属于共同二式空间。故每个含迹项在全交替后都落入 $B$。

## 两个方向

若 $L_\eta\in\mathcal U$，施以 $\operatorname{Alt}K$。免费项落入 $B$，含迹项由上节处理，其余项利用逐槽恒等式即可。反过来，$L(B)\subseteq\mathcal F$。含某一 $\omega_\lambda$ 的单个生成元在展开 $\operatorname{Alt}$ 后，每一个带符号置换都等于将四个 $A_j$ 重排后直接作用在 $\omega_\lambda$ 上，因为 $\omega_\lambda$ 已交替。每一种重排都能通过读出前后的左右乘实现。由 $K_{L_\eta}=\eta$ 和 $K$ 单射即可完成证明。

## 独立方向

此等价给出对任一有限有理线性组合的完全判据。约去 $B$ 后，不同目的四式是否可由若干给定观测在同一层生成，转成四个指标上的共同端同态作用和有理线性张成。若某个给定四式不满足共同不变性，含迹步骤可能产生新的非共同二式；该情形没有包含在本页中。


## 八轴目标

在三十二维的实际表中，取任意非空的同一标记空间上的标架族，$d\ne0$。记 $P_8$ 为八轴投影，$P_9$ 为包含标记轴的九轴投影。
$$
 P_8\in\mathcal U\quad\Longleftrightarrow\quad\Omega\in\mathcal V.
$$
这是因为 $P_9-P_8$ 属于 $\mathcal F$，前页的 $S(P_9)=\Omega/96$ 给出必要性。反之，若 $\Omega\in\mathcal V$，上面的判据给出 $L_\Omega\in\mathcal U$。已有 $P_8=U(L_\Omega+V)$，其中 $U,V\in\mathcal F$，故得到充分性。

[Lean 中的 orbit](KSFinalYShuffle.lean) 使用未交替的四槽作用张成。给定读出均为交替四式时，该张成对相邻指标交换封闭，因而对完全交替封闭。对交替目标，和 $B$ 相加后的成员判据与此处相同。形式化中先对四槽使用未归一化的交替和，左逆处再除以 $24$。
