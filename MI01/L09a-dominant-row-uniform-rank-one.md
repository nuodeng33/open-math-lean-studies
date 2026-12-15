# L09a：任意列数的大行支撑；正秩一邻域不再限制任何标量质量

**主定理。** 设 $2<q<4$，$p=q/(q-1)$。写
$$
 V=\begin{pmatrix} a^t\\ b^t\end{pmatrix},\qquad
 a,b\in\mathbb R_{\ge0}^n,\quad \|a\|_2=1,\quad \|b\|_2=m,\quad h=a^tb .
$$
有只依赖 $q$ 的 $\epsilon_q>0$，使条件
$$
 \boxed{\quad m^{q-2} b_i^2\le \epsilon_q h a_i b_i
             \qquad(1\le i\le n)\quad} \tag{1}
$$
足以推出下述两式。令 $I$ 为 $V$ 的正槽集合，$F(U)=\|U\|_q^q$，$J_q(V)=(VV^*)^{q/2-1}V$，$\Lambda_{ij}=J_q(V)_{ij}/V_{ij}^{q-1}$ 仅在 $I$ 定义。则这些权严格正，对任意相容有限复矩形块阵 $T,W$（$T$ 在 $I$ 外为零，$W$ 不受此限）有
$$
 \boxed{\quad
 F(T)\le\sum_I\Lambda_{ij}F(T_{ij}),\qquad
 \|W\|_p^p\ge\sum_I\Lambda_{ij}^{1-p}\|W_{ij}\|_p^p .
 \quad} \tag{2}
$$
上界取等恰在补零及块行、列酉变换后 $T=V\otimes Y$，故常数尖锐。$m>0$ 时 (1) 自动给 $m^{q-2}\le\epsilon_q$，因为求和后 $h^2\le m^2$。上界的充分条件与 [L08a](L08a-dominant-column.md) 的主列条件不同，此处是**任意长度主行**。第二节合并 [L09](L09-rank-one-uniform-columns.md)，对 $2<q\le3$ 得到仅依赖指数的相对秩一邻域。经典证明，未 Lean，未主张首创。

## 1. 主行证明

取伴随，按 $n$ 行两列作证，标量表 $V^t=[a,b]$。补零至所有块同阶。删去两槽都零的行，其余 $a_i>0$（$m>0$ 时由 (1)）。用独立的左酉变换使主列各块为 $a_i X_i,\ X_i\succeq0$，短列写为 $b_i N_i$。置
$$
 Y=\big(\sum_i a_i^2 X_i^2\big)^{1/2}.
$$
若 $m>0$，则 $h>0$。仅用短列的一次右酉变换，使
$$
 \bar N=\sum_i\frac{a_i b_i}{h}N_i\succeq0 .
$$
这是对平均阵的极分解，**不要求每个 $N_i$ 半正定**。零槽的 $N_i$ 直接取 $Y$。以下先证 $m>0$。

记 $s=q/2,\ \beta=s-1$，沿用 L08a §§1–2 的 $\mathfrak D$ 和余差，具体为
$$
 \mathfrak D(P,Q)=\operatorname{tr}(P^s-Q^s-sQ^\beta(P-Q)),\quad
 b(U)=F(U)-F(Y)-q\operatorname{Re\,tr}Y^{q-1}(U-Y),\quad
 \ell(K)=\operatorname{tr}Y^{q-2}KK^* .
$$
为免混淆，$b(U)$ 是函数，$b_i$ 是短列权。总有
$$
 k(U)=\mathfrak D(UU^*,Y^2)=b(U)-s\ell(U-Y)\ge0,
 \qquad k(U)\gtrsim b(U)\quad(U\succeq0).
$$
后一式见 L08a §2 的两谱基估计。所有隐常数仅依赖 $q$。

记主、短列为 $B,A$，把所有形状换为 $Y$ 的两列为 $B_0,A_0$。写
$$
 M=(aa^t+bb^t)^\beta,\quad M_0=aa^t,\qquad
 D=\sum_i a_i^2 b(X_i),\quad R=\sum_i h a_i b_i b(N_i).
$$
对列 $L$ 及其基点 $L_0$，记
$$
 E_M(L)=\operatorname{tr}(M\otimes Y^{q-2})(L-L_0)(L-L_0)^*,\qquad
 \mathfrak D_L=\mathfrak D(LL^*,L_0 L_0^*).
$$
与 L08a 式 (6) 一样，从 $[B_0,A_0]=V^t\otimes Y$ 展开，所有一次项抵消，(2) 的上界亏量精确为
$$
 \begin{aligned}
 \Psi&= C_B+C_A-\mathfrak D(BB^*+AA^*,B_0B_0^*+A_0A_0^*),\\
 C_B&=\sum_i a_i(Ma)_i b(X_i)-s E_M(B),\\
 C_A&=\sum_i b_i(Mb)_i b(N_i)-s E_M(A).
 \end{aligned}\tag{3}
$$

**标量权。** 算子单调性给
$M_0\preceq M\preceq M_0+m^{q-2}I$。
另有
$$
 M[a,b]=[a,b]\begin{pmatrix}1&h\\h&m^2\end{pmatrix}^{\beta}
         =[a,b]\begin{pmatrix}x&y\\y&z\end{pmatrix},\qquad
 x\ge1-O(m^{q-2}),\quad y\ge(1-O(m^{q-2}))h,\quad z\ge0 .\tag{4}
$$
第一式为奇异值分解。对 $m\le1/2$，两标量谱值 $\lambda_+\in[1,1+m^2],\ \lambda_-\in[0,m^2]$，差商
$L=(\lambda_+^\beta-\lambda_-^\beta)/(\lambda_+-\lambda_-)=1+O(m^{q-2})$，
故 $y=hL$，$x=\lambda_-^\beta+(1-\lambda_-)L$，得到相对误差，且所有在用权正。

**主列。** 在 $C_B$ 中换 $M=M_0$ 得 $C_B^0$。由 $B^*B=Y^2$，仅主列的等式给
$$
 C_B^0-\mathfrak D_B=\sum_i a_i^2 F(X_i)-F(Y)
                =\sum_i a_i^2 k(X_i)\gtrsim D .\tag{5}
$$
因为 $C_B^0\le D$，也有 $0\le\mathfrak D_B\le D$。又由 (4) 与 $M\preceq M_0+m^{q-2}I$，利用 $s\ell(X_i-Y)\le b(X_i)$，得
$C_B\ge C_B^0-O(m^{q-2}D)$。
因此可先固定足够小的 $\eta=\eta(q)>0$，再取 $\epsilon_q$ 足够小，使
$$
                         C_B-(1+\eta)\mathfrak D_B\gtrsim D .\tag{6}
$$

**短列。** $E_{M_0}(A)=h^2\ell(\bar N-Y)$。由于 $\bar N\succeq0$，有某个 $c_q\in(0,1)$ 使
$$
 s h^2\ell(\bar N-Y)\le(1-c_q)h^2 b(\bar N)
                       \le(1-c_q)R .
$$
最后一步为 $b(\cdot)$ 的凸性。由 (4) 以及 (1)，
$$
 C_A\ge(1-O(m^{q-2}))R-s E_{M_0}(A)
                    -m^{q-2}\sum_i b_i^2 b(N_i)
           \ge(c_q-O(\epsilon_q))R .\tag{7}
$$
还需控制 $\mathfrak D_A$。由 [L08](L08-triangular-stability.md) 式 (7) 的线段积分估计，与 L08a 式 (13) 相同，
$$
 0\le\mathfrak D_A\lesssim e_{A_0}(A-A_0)+F(A-A_0)
       \lesssim m^{q-2}\sum_i b_i^2 b(N_i)\le\epsilon_q R
                  \quad\text{（末步常数可依赖 $q$）}.
$$
其中 $e$ 为 L08 式 (7) 的左右带权二次量；$A_0=b\otimes Y$ 的两侧权不超过 $m^{q-2}I\otimes Y^{q-2}$，而 $F(A-A_0)$ 用右 Gram 三角不等式和权 $b_i^2/m^2$ 的 Jensen。故无行数因子。

最后对 (3) 用 L08a 式 (3) 的准次可加性，把总 $\mathfrak D$ 控于 $(1+\eta)\mathfrak D_B+(1+\eta^{-1})\mathfrak D_A$。与 (6)、(7) 合并并取小 $\epsilon_q$，得 $\Psi\gtrsim D+R$。这也证明取等分类，因各活跃权正且 $b(U)=0$ 当且仅当 $U=Y$。$m=0$ 时仅用 (5) 即可。对偶按 L08 §5 在原支撑上作标准加权 Schatten 范数对偶，得 (2) 第二式。

## 2. 与 L09 合用：正秩一相对邻域的统一宽度

固定 $2<q\le3$。存在 $\rho_q>0$ **只依赖于指数**，使对任意有限 $n$、任意正欧氏单位向量 $u\in\mathbb R^2,v\in\mathbb R^n$，以及任意
$$
                   |V_{ij}-u_i v_j|\le\rho_q u_i v_j ,
$$
(2) 的全输入加权支撑与上界取等刚性成立。特别是对于与 $V$ 成比例的块范数表，原上界成立。允许 $u$ 任一正分量、$v$ 任一正分量趋零；若原表有整零列，先删去；单行问题另由 Gram 三角不等式直接处理。

证明：交换两行后令 $u_1\ge u_2$。先规定 $\rho_q\le1/3$，将 $V$ 整体除以其第一行欧氏范数，记两行为 $a^t,b^t$。权 $\Lambda$ 不随整体缩放改变。置 $\lambda=u_2/u_1$，则
$$
 \tfrac12\lambda a_i\le b_i\le2\lambda a_i,\qquad
 m\le2\lambda,\quad h\ge\lambda/2,\quad b_i\le4h a_i .
$$
因此只要 $4(2\lambda)^{q-2}\le\epsilon_q$，(1) 成立，此时无需限制 $v$ 的分量下限。其余情形 $u_2$ 有只依赖 $q$ 的正下限，使用 L09 并将 $\rho_q$ 缩小至相应阈值即可。证毕。

**边界。** 第 2 节不要求贴近的每列同样大，但要求每一列的相对误差都小，不能替换为单一的总 Frobenius 误差或小的次奇异值。即使上界的邻域宽度与所有标量质量无关，下界的普通压缩比较仍需检查相应的低指数梯度表，不能直接套用任意正权。
