# 一枚可动中心行列式，足以替代所有高阶子式

**代数手证，待独立核验。** [直线检验第四节](RADIAL.md)在域上只用一枚行列式。这里给出幂零底上的定量版本。允许行列式的每一层都发生抵消。所得精度依赖检测宽度，不用事先知道哪个较小的子式可逆。

[同阶精确版](../OneDet/EXACT.md)把这里的 $(N+3)^{r+1}$ 完全消去，并给出 Lean 证明。本页保留较早的逐个估价方法以便独立比较。

设 $K$ 为特征零微分域，导子记作 $\partial$。令 $R=K[[t]]$，逐系数微分，故 $\operatorname{ord}_t(\partial x)\ge\operatorname{ord}_t x$，这一点在分式域也成立。给 $h_0\in R$，令
$$
 h_i=\partial^i h_0/i!,\qquad
 \Delta_d=\det(h_{i+j})_{0\le i,j<d},\qquad \Delta_0=1.
$$
固定 $N\ge r\ge0$ 及 $M\ge1$。若
$$
         \operatorname{ord}_t\Delta_{r+1}\ge M(N+3)^{r+1},            \tag{1}
$$
则
$$
              (h_{i+j})_{0\le i\le N-r,\ 0\le j\le r}
$$
的全部 $r+1$ 阶子式模 $t^M$ 为零。不声称此处的损失最优。若原始输入只给到式 (1) 的有限精度，把 $h_0$ 任意提升后逐次微分即可。

写 $v_i=\operatorname{ord}_t\Delta_i$，零元取无穷。存在 $0\le d\le r$ 使 $v=v_d$ 有限且
$$
                    v_{d+1}\ge M+(N+2)v.                             \tag{2}
$$
否则从 $v_0=0$ 逐步代入严格反向不等式，就有 $v_{r+1}<M(N+3)^{r+1}$，矛盾。若 $d=0$，所有 $h_i$ 都在 $t^M R$ 中，结论成立。

设 $d>0$。在分式域上解
$$
      Q(z)=\sum_{j=0}^d q_jz^j,\quad q_d=1,\qquad
      E_i(Q):=\sum_{j=0}^d q_j h_{i+j}=0\quad(0\le i<d).
$$
由 Cramer 法则，所有 $q_j$ 的阶至少 $-v$。再由最后一列的消去，
$$
              E_d(Q)=\Delta_{d+1}/\Delta_d .
$$
写
$$
     \partial Q+z^2\partial_z Q=(dz+c)Q+P,\qquad \deg P<d.
$$
这里 $\partial$ 只动系数，$c=-q_{d-1}$，故其阶至少 $-v$。对任意 $i$，
$$
        \partial E_i(Q)=c E_i(Q)+(i+d+1)E_{i+1}(Q)+E_i(P).          \tag{3}
$$
特别地，$i<d$ 时，$E_i(P)$ 的阶至少为 $v_{d+1}-v$。用同一份 $d$ 阶矩阵反解 $P$ 的系数，所得阶至少为 $v_{d+1}-2v$，于是该界对所有 $E_i(P)$ 也成立。若 $v_{d+1}$ 无穷，此处就是 $P=0$。

现在按 (3) 逐次前推。每次微分不会降低阶，乘 $c$ 最多损失 $v$，非零整数 $i+d+1$ 可逆。故对 $0\le i\le N$ 都有
$$
             \operatorname{ord}_t E_i(Q)\ge v_{d+1}-(i+2)v\ge M .
$$
在待检方阵中，把下标 $d$ 那一列替换成由 $Q$ 给出的列组合，不改变行列式，因为该列系数为一。其他列仍在 $R$ 中，新列已在 $t^M R$ 中。这就证明了结论。

实际使用时 $K$ 是变量 $H,v,w$ 的有理函数域，$\partial$ 仅沿 $H\mapsto H+sv$ 微分。因而只用方向变量和一个中心可动的子式。若把 $H$ 先固定为一个数值，(3) 中已知的零式便不能求导，这种简化不成立。
