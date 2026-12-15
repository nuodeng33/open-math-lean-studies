# U18：交叉投影退化时的共同双曲线与双向秩一分解

**范围。** 沿用 [U16](U16-four-node-projection.md)、[U17](U17-simple-global-spectrum.md) 的二阶块上界严格违例全局极值条件，假设 U16 的 $A_0,B_0$ 线性相关。以下推出全局、逐格共同的双曲线方程（允许退化为两条直线）。若双曲线不退化，左右交叉分解还必须选中相同的轴。只是经典必要条件，未 Lean；没有宣称已排除投影退化或其他极值。

## 1. 退化投影的核

采用 U12 实规范，令 $D_{12}=\Delta=\operatorname{diag}(x_1,x_2)$、其余 $D_{ij}=I$，
$$
T_{ij}=P_i D_{ij} U_j^T,\quad
P_1^T(\Theta_L)_{12}P_2=kI,\quad
U_1^T(\Theta_R)_{12}U_2=\operatorname{diag}(w_1,w_2),\quad k,w_h>0 .
$$
$x_1,x_2$ 不同且均不为 $1$。两对 $m_i,n_j$ 中每一对都不能同时为零。例如若 $m_1=m_2=0$，则 U10 的核方程给 $A n_1=B n_2,\ C_0 n_1=D n_2$。非零核迫 $n_1,n_2$ 都不为零、$AD=BC_0$，且另两个方程给 $a=c,\ b=d$。这和 U16 §3 中相同 $\ell$ 对应的对角 $\tau$ 严格更大相矛盾。另一对同理。

由 U16 (3) 及 $x_1\ne x_2$，$B_0\ne0$。U17 证明 $\Theta_L,\Theta_R$ 有相同的四个不同正谱点，记其集合为 $\Lambda$。常数、恒等函数、$t^\kappa,t^{-\kappa}$ 是 $\Lambda$ 上实函数空间的基。故 $\Phi$ 恰有秩一，
$$
 V=\{ f:\Lambda\to\mathbb R:\ \Phi(f(\Theta_L),f(\Theta_R))=0\}
$$
为三维实空间，包含常数和恒等函数。

若 $f\in V$，记 $F_L=f(\Theta_L),\, F_R=f(\Theta_R)$，
$$
 P_1^T(F_L)_{12}P_2=K_f,\qquad
 U_1^T(F_R)_{12}U_2=J_f.
$$
两者对角。模去常数后，$f\mapsto K_f$ 和 $f\mapsto J_f$ 各是到二阶实对角阵空间的同构。确实，若 $K_f=0$，则 $F_L$ 块对角且与 $\Theta_L$ 交换，故两个对角块经可逆交叉块 $(\Theta_L)_{12}$ 相似。若不是标量阵，则二者各有两个不同谱值；在匹配谱值的正交基里，$\Theta_L$ 各块都对角，已由 Ma 配对情形排除。若是标量阵，则 $f$ 为常数。右侧同理。

对任意 $f\in V$ 有 $F_L T=T F_R$。定义
$$
 E^L_{ij}(f)=(F_LT)_{ij}T_{ij}^{-1},\qquad
 E^R_{ij}(f)=T_{ij}^{-1}(F_LT)_{ij}.
$$
由对角的 $K_f,J_f$，
$$
\begin{aligned}
 E^L_{ij}(f)&=(F_L)_{ii}+P_i^{-T} K_f D_{3-i,j}D_{ij}^{-1}P_i^{-1},\\
 E^R_{ij}(f)&=(F_R)_{jj}+U_j^{-T} J_f D_{i,3-j}D_{ij}^{-1}U_j^{-1}.
\end{aligned}
\tag{1}
$$
所以左右都是实对称阵，又由 $T_{ij}$ 相似。特别地 $E^L_{ij}(f)$ 与 $T_{ij}T_{ij}^T$ 交换，因 $E^L_{ij}(f) T_{ij}=T_{ij}E^R_{ij}(f)$；故也与原始左 Euler 边际 $E^L_{ij}(t)$ 交换，包含局部奇异值相同的情形。

## 2. 两个独立的秩一更新

在 $V$ 中选 $f$ 使 $K_f=k\operatorname{diag}(1,0)$，令 $g(t)=t-f(t)$，则 $K_g=k\operatorname{diag}(0,1)$。这里 $g$ 仅表示第二个谱函数，不是压缩系数 $g_{ij}$。将相应总算子记为 $F_L,G_L$ 和 $F_R,G_R$；$1,f,g$ 线性无关。

对于每列 $j$，令 $F_j=\bigoplus_i E^L_{ij}(f),\ G_j=\bigoplus_i E^L_{ij}(g)$。由 (1)，存在
$$
 F_j=F_L+u_j u_j^T,\qquad G_j=G_L+v_j v_j^T,\qquad
 \operatorname{span}(u_j,v_j)^\perp=\operatorname{ran}T_{:j}.
\tag{2}
$$
具体地，设 $a_i=P_i^{-T}e_1,\ b_i=P_i^{-T}e_2$；则
$$
 u_1=\sqrt k(a_1,-a_2)^T,\quad
 u_2=\sqrt k(x_1^{-1/2}a_1,-x_1^{1/2}a_2)^T,
$$
$v_1,v_2$ 以 $b_i,x_2$ 同样定义。两向量独立且与列空间正交，维数给最后等号。$F_L,G_L$ 交换，$F_j,G_j$ 也交换：在每格后两者之和是原边际，第 1 节已经证明各项与和交换。

对固定列略去下标，以 $u\wedge v=uv^T-vu^T$，展开交换子得
$$
 (F_Lv)\wedge v+u\wedge(G_Lu)+(u^Tv)\,u\wedge v=0.
$$
向 $\operatorname{span}(u,v)$ 的正交补投影左侧第一因子，用 $u,v$ 独立得 $F_Lv,G_Lu$ 都在该平面。故有实数 $A,B,C,D$（暂为本列常量）
$$
 F_Lv=Bv+Au,\qquad G_Lu=Cu+Dv,\qquad A+D+u^Tv=0.
\tag{3}
$$

## 3. 全局和逐格是同一个方程

$\Theta_L$ 的任何非零特征向量都不可能同时垂直于 $u,v$。反之它在 $\operatorname{ran}T_{:j}$，由 $T$ 可逆，$T^{-1}$ 将它送到只支撑于块列 $j$ 的 $\Theta_R$ 特征向量，这与 $(\Theta_R)_{12}$ 可逆矛盾。因此把 (3) 投到每个全局谱点上，有
$$
(f(t)-B)(g(t)-C)=AD\quad(t\in\Lambda).
\tag{4}
$$
这是二元齐次线性方程组有非零解的行列式条件，不要求 $A,D$ 非零。两列各有 (4)，而 $1,f,g$ 线性无关，相减得两列的 $B,C,AD$ 分别相同。又由 (3)，
$$
 (F_j-BI)(G_j-CI)=(F_L-BI)(G_L-CI)
 +(A+D+u^Tv)u v^T=AD I .
$$
将 $f,g$ 分别减去 $B,C$ 后重命名为 $z,w$，记 $a=B+C,\ c=AD$。结论是
$$
 \boxed{\quad t=a+z+w,\qquad zw=c\quad}
\tag{5}
$$
同时成立于总谱、每格左边际、每格右边际。右边际由相似得到。式 (5) 在矩阵上理解为恒等项乘单位阵。$c$ 可以为零；从未把逐格 $z,w$ 假设成总谱外某个预设的函数演算。

## 4. 当 $c\ne0$ 时右侧必须选择同一轴

设 $Z_L=z(\Theta_L), W_L=w(\Theta_L)$，右侧同理。$J_z,J_w$ 是两个非零实对角阵，和为 $\operatorname{diag}(w_1,w_2)$。对每行 $i$，右边际直和 $\widehat Z_i=\bigoplus_j E^R_{ij}(z)$ 与 $Z_R$ 之差秩为 $\operatorname{rank}J_z$，且核包含 $\operatorname{ran} T_{i:}^T$。由 (1) 的同样分解即得，这里允许对角元任意符号。关于 $\widehat W_i,W_R$ 类似。因 $\widehat W_i=c\widehat Z_i^{-1}, W_R=c Z_R^{-1}$，两个秩相同。若均为二，两差的核都恰为 $\operatorname{ran}T_{i:}^T$。逆之差的核为 $Z_R\ker(\widehat Z_i-Z_R)$，所以这个二维空间被 $Z_R$ 保持，也被 $\Theta_R=aI+Z_R+c Z_R^{-1}$ 保持。由 $T^T$ 可逆且交织 $\Theta_L,\Theta_R$，$\Theta_L$ 便保持第 $i$ 个整块行，与它的交叉块可逆矛盾。

故两者都秩一，分别占不同轴，非零元即各轴原来的正权。还要排除 $J_z$ 占第二轴。在左侧由 $Z_LW_L=cI$ 的交叉块和
$(Z_L)_{12}=k a_1 a_2^T,\ (W_L)_{12}=k b_1 b_2^T$ 得
$$
 (Z_L)_{ii} b_i\in\mathbb R a_i,\qquad
 (W_L)_{ii} a_i\in\mathbb R b_i.
$$
例如上右块为 $(Z_L)_{11} b_1 b_2^T+a_1 a_2^T(W_L)_{22}=0$ 乘 $k$；下左块同理。记 $p_{ih}=P_i e_h,\ q_{jh}=U_j e_h$，将它们视为嵌入各自行列的向量。由对称性和交叉块的方向，$Z_L p_{i2}=\lambda_i p_{i1}$，其中 $\lambda_i\ne0$，因 $Z_L$ 可逆。若 $J_z$ 占第二轴，同理 $Z_R q_{j1}=\mu_j q_{j2}$，其中 $\mu_j\ne0$。

将 $T=\sum_{ij,h}D_{ij,h} p_{ih} q_{jh}^T$ 代入 $Z_L T=T Z_R$。比较基矩阵 $p_{i1}q_{j2}^T$ 的系数，得 $D_{ij,2}\lambda_i=D_{ij,1}\mu_j$。这迫二阶表 $(D_{ij,1}/D_{ij,2})$ 秩一，与 $x_1\ne x_2$ 矛盾。所以 $J_z$ 只能占第一轴。此时两侧的每个更新都是正半定秩一；$z$ 在全局和每格均可逆，$w=c/z$。这些约束仍不单独解决退化分支。
