# 为什么一个实周期能检验任意高的张量次数

沿用 [标架公式](FIELD.md)，本页以同一字母表示向量及其 Clifford 矩阵。记
$$
 P=AB,\quad G_i=C_iD_i,\quad X_i=C_iB,\quad Y_i=AD_i .
$$
$P,G_1,G_2,G_3$ 两两交换。$P^2=-I,\ G_i^2=-r_iI$。由 $s^2=2,\ t^2=3$ 得到
$$
 J=W+sM_1+tM_2+stM_3,
$$
其中
$$
 W=\mu_0 P+\sum_{i=1}^3\mu_iG_i,\qquad
 (\mu_0,\mu_1,\mu_2,\mu_3)=(ac,2be,3be,6be),
$$
$$
 \begin{aligned}
 M_i&=R_i+S_i,\qquad R_i=bcX_i+aeY_i,\\
 S_i&=\eta_i(C_jD_k+C_kD_j),\qquad
 (\eta_1,\eta_2,\eta_3)=(3be,2be,be).
 \end{aligned}
$$
后两行取 $\{i,j,k\}=\{1,2,3\}$。[逐坐标展开](KSFinalQuarticExpand.lean) 及 [四个系数的提取](KSFinalQuarticCoefficients.lean) 不需要选择近似实根。

## 先看自同态的独立证法

若有理矩阵 $Z$ 与 $J$ 交换，由四个域基元的有理无关性，$Z$ 分别与 $W,M_1,M_2,M_3$ 交换。写 $W=\mu_0P+S$。因为 $[P,W]=0$，$B_0=[P,Z]$ 仍与 $W$ 交换，且与 $P$ 反交换。故
$$
 [S,B_0]=-2\mu_0 P B_0.
$$
用 [适配内积](../Half/KSFinalSides.lean) 使 $P$ 的左右乘保长，$G_i$ 的左右乘使长度平方乘以 $r_i$。按 $q$ 记长度平方。应用 $q(u-v)\le2q(u)+2q(v)$ 以及三项和估计得到
$$
 q([S,B_0])\le16(4d+45)(be)^2 q(B_0).
$$
若 $B_0\ne0$，右边严格小于 $4\mu_0^2q(B_0)$，与等式矛盾。因此 $Z$ 与 $P$ 交换。取 $M_i$ 在 $P$ 共轭下的反号部分得到 $R_i$。由于 $X_i,Y_i$ 交换、$X_i^2=r_i I,\ Y_i^2=I$，从 $R_i^2$ 减去标量部分可以取得 $X_iY_i$ 的非零倍。$R_i$ 和 $R_i X_iY_i$ 对 $X_i,Y_i$ 的系数矩阵行列式是 $(bc)^2r_i-(ae)^2\ne0$。因此 $Z$ 与 $X_i,Y_i$ 也交换。由 [全周期判定](KSFinalQuarticRecovery.lean)，这正好是要求它与所有周期交换。

## 张量需要使用括号

设 $\mathfrak h$ 是一个含有 $W,M_1,M_2,M_3$ 并对 $[X,Y]=XY-YX$ 封闭的有理矩阵线性空间。欲证明 $\mathfrak h$ 含所有不同轴的二字，不能直接使用上段的 $R_i^2$。此处只能保证括号封闭。我们改用确实保持 $\mathfrak h$ 的线性算子
$$
 L=-\tfrac14\operatorname{ad}(W)^2,\qquad
 \lambda_0=\mu_0^2,\quad \lambda_i=r_i\mu_i^2.
$$
有 $\lambda_i>0$ 且 $\lambda_0>16(\lambda_1+\lambda_2+\lambda_3)$。

一条交叉二字只与两个对应的对角二字反交换，和其余对角二字都交换。若对应的是第 $u,v$ 两个对角块，设 $a,b$ 是这两个含系数的对角项。于是 $[W,Z]=2(a+b)Z$，且 $W$ 与 $a,b$ 交换。因此
$$
 L Z=-(a+b)^2Z,\qquad
 (L-(\lambda_u+\lambda_v)I)^2 Z=4\lambda_u\lambda_v Z.
$$
[计算](KSFinalModePair.lean) 同时适用于这对下标给出的两个交叉槽的任意线性组合。

记 $a_0=\lambda_0+\lambda_i,\ b_0=4\lambda_0\lambda_i$，
$c_0=\lambda_j+\lambda_k,\ e_0=4\lambda_j\lambda_k$。
$R_i$ 满足第一对参数的二次关系，$S_i$ 满足第二对。由上面的间隔得到
$$
 (a_0-c_0)^2>2(b_0+e_0).
$$
对 $M_i$ 施加 $(L-c_0 I)^2-e_0 I$，$S_i$ 消失，结果为
$$
 mR_i+n(L-a_0 I)R_i,\qquad
 m=(a_0-c_0)^2+b_0-e_0,\quad n=2(a_0-c_0).
$$
再施加 $L-a_0 I$，两行系数的行列式
$$
 m^2-n^2 b_0
 =(a_0-c_0)^2\bigl((a_0-c_0)^2-2(b_0+e_0)\bigr)+(b_0-e_0)^2
$$
严格为正。故 $R_i\in\mathfrak h$。这里用的是对一般有理向量空间成立的 [Frequency.separate](KSFinalFrequency.lean)，没有先验的同时对角化假设。

## 取回全部二字

因为 $P G_i=-X_iY_i$，对 $R_i$ 再施加一次 $L-a_0 I$ 就给出
$$
 2\mu_0\mu_i\left(ae X_i+bc r_iY_i\right).
$$
这与 $R_i$ 合起来再用同一个非零行列式，得 $X_i,Y_i\in\mathfrak h$。由
$$
 [X_i,[X_i,W]]/(4r_i)=\mu_0P+\mu_i G_i
$$
对三个 $i$ 求和减去 $W$，得到 $2\mu_0P$。至此 $P,X_i,Y_i$ 均已得到。它们允许先用括号取得全部以轴 $B$ 为共同端点的二字，再从共同端点取得任意二字。见 [KSFinalLieAxes](KSFinalLieAxes.lean)、[KSFinalLieCenter](KSFinalLieCenter.lean)、[KSFinalLieClosure](KSFinalLieClosure.lean)。

## 对任意有理输入实行同一检验

张量坐标按所有下标串 $(i_1,\dots,i_n)$ 给出。导子 $D_A$ 是把矩阵 $A$ 逐槽作用后求和。逐槽展开可见，不同位置的两次作用交换，同一位置的两次作用就是矩阵乘积，因此
$$
 D_{[A,B]}=D_A D_B-D_B D_A .
$$
固定有理张量 $T$。$D_A T=0$ 的有理矩阵 $A$ 构成括号封闭的有理线性空间。若 $D_J T=0$，在每个坐标上用 $1,s,t,st$ 分离，即知该空间包含 $W,M_1,M_2,M_3$，从而包含全部旋转二字。任一单位正交标架 $(u,v)$ 的 $F(u)F(v)$ 都是这些二字的实线性组合，因为对角项之和为 $\langle u,v\rangle I=0$。这给出 [universal_tensor](KSFinalEveryTensor.lean)。

不同的有理张量允许独立检验。标架在所有次数和所有有理输入中保持固定。这里有理性不可省去，四个实数的有理线性无关不能分离任意实系数。矩阵的无穷小作用、张量槽和系数变化均已进入 Lean。将其解释为极化 Hodge 结构的张量不变量，使用的是圆作用与其导子的通常对应。
