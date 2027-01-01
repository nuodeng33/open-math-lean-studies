# 线性秩界的临界等号　不要求算子幂零

与 [第一份](./rank-slope-I.zh.md) 合用，补齐临界值。所用实际开曲线来自 normal/general/149。末步互补幂取迹与 exterior/torsion-reader 的一般伴随箭头计算独立重合，以下记明如何在特征多项式模型内具体应用，以及得到任意算子的结果。

**工作手证。** 任意 $X$ 光滑连通复射影，$P$ 为 $X[t]/t^m$ 上秩 $d$ 的实际丛，$U$ 为任意全局自同态。令 $j\ge1$ 且 $j<m$。则
$$
 \boxed{\quad dj\le m\quad\Longrightarrow\quad
            [t^j]\,C_p(P,U)\in A^p_\mathbb C(X).\quad}                 \tag{1}
$$
故非代数方向的第一项系数强迫 $d\ge m+1$。这里并未声称下界可达。

## 一　归约到秩等于厚度，特征根都被参数整除

第一份证明处理严格不等式，并给出如下归约。取分歧 $t=z^b$ 后，精度 $M=bm$，次数 $h=bj$。若 $M=hd$，在某次按特征根常数项分裂时出现两个以上的块，则每块秩变小，严格不等式适用。未分裂时扣掉相同的常数特征值。若秩一，算子就是标量，读数立即代数。故不妨 $d\ge2$。在 $h\ge2$ 时，末格保留模 $z^{M-d+1}$ 的精度，确有 $M-d=d(h-1)\ge h$。除以 $z$ 后剩余 $M-d=(h-1)d$，仍是取等情形，继续递推。

故只须处理 $h=1,\ M=d$。以下用 $r$ 记这个 $d$，$P$ 记此时的丛，$N$ 记扣常数项后的算子，有
$$
             f(N)=0,\qquad f(y)=y^r+\sum_{i=1}^r z^i c_i(z)y^{r-i},
             \quad c_i(z)\in\mathbb C[z]/z^r.                          \tag{2}
$$
特征根只用于前述归约。以下仅要求 (2)，甚至原丛秩可以与 $r$ 不同。

## 二　末步只用一份多项式差商

记 $M_0$ 为把 $P$ 忘到 $X$ 的丛，$T$ 表示乘 $z$。在 $M_0$ 上 $T^r=0$ 且 $TN=NT$。取参数 $\lambda$，置
$$
 \begin{aligned}
 g_\lambda(y)&=y^r+\sum_{i=1}^r \lambda^i T^i c_i(T) y^{r-i},\\
 D_\lambda &= T-\lambda N,\qquad
 Q_\lambda=\frac{g_\lambda(T)-g_\lambda(\lambda N)}{T-\lambda N}.
 \end{aligned}                                                         \tag{3}
$$
右端为差商多项式在交换算子上的值，不作矩阵求逆。由 $g_\lambda(T)=0$ 和 $g_\lambda(\lambda N)=\lambda^r f(N)=0$，
$$
                       D_\lambda Q_\lambda=Q_\lambda D_\lambda=0 .
$$
原点二者为 $T,T^{r-1}$，核像相合。由适当性可取含零的实际 Zariski 开集 $U_0\subset\mathbf A^1$，使二者在 $X\times U_0$ 的秩不低于原点。零复合迫使秩均恒定。底光滑，故核像为子丛。以 $\mathcal M$ 记 $M_0$ 的常值拉回，以 $A=\operatorname{im}Q_\lambda$、$B=\operatorname{im}D_\lambda$ 给出两条列
$$
   0\to A\to\mathcal M\xrightarrow{D_\lambda} B\to0,\qquad
   0\to B\to\mathcal M\xrightarrow{Q_\lambda} A\to0.                    \tag{4}
$$
按 exterior/torsion-reader 式 (3)，$Q_\lambda$ 就是所需 $J$。因而可直接由该页的几何引理完成证明。为方便核对，附述差商计算对其归一常数的影响。

## 三　核对末步节点矩阵

取 $H=P/zP$，选光滑分裂 $M_0=\bigoplus_{i=0}^{r-1}H_i$，$H_i=z^i H$，$T$ 为向下移位。全纯结构、$N$ 都是下三角 Toeplitz 矩阵。沿式 (4) 将两列各在一张 $\mathbf P^1_s$ 上推核至核张 $\mathcal O(1)$，所用截面在 $s=0$ 消失。在 $s=1$ 按共同 $\mathcal M$ 粘合，在 $s=0$ 按分次 $A\oplus B$ 粘合。按 normal/general/149，所得 $p$ 份 $X$ 形式、一份 $d\lambda$ 及一份两节点曲线 $H^1(\mathcal O)$ 的读数 $\rho_p$ 落在复化代数张成。

以 $Q_\lambda H_0$、$D_\lambda(H_0+\cdots+H_{r-2})$ 分别作 $A,B$ 的光滑标架。第一列的适配基由恒等基末项改为 $Q_\lambda|_{H_0}$ 得到，第二列保留首项而将第 $i$ 项改为 $D_\lambda|_{H_{i-1}}$，$1\le i<r$。两基在参数零相同。由
$$
 Q'_0=T^{r-2}N+c_1(0)T^{r-1}
$$
知 $s=1$ 处粘合一阶矩阵为
$$
 K=(T^{r-2}N+c_1(0)T^{r-1}) E_{0,r-1}
                             +\sum_{i=1}^{r-1}NE_{i-1,i},
$$
其中 $E_{i,j}$ 为块矩阵单位，$s=0$ 是固定置换。

用相同 $(1,0)$ 联络在每份 $H$ 上重复，参数零的沿 $X$ Atiyah 代表在两节点严格相合。每条分量上的一阶变形与沿 $X$ 的 Atiyah 代表都保持核过滤，取迹只剩 $A,B$ 两份分次贡献，两条分量相同，在 $H^1(\mathcal O)$ 投影内为零。故只需在 $s=1$ 回读 $\pm\operatorname{Tr}(K F^p)/p!$，其中 $F$ 是上述联络与 $M_0$ 全纯结构的交换子。它仍是下三角 Toeplitz。对每个 $1\le i<r$，
$$
 \operatorname{Tr}(N E_{i-1,i}F^p)
     =\operatorname{tr}((F^p N)_{i,i-1})=[z]\operatorname{tr}(N F^p),
$$
而 $T^{r-2}N E_{0,r-1}$ 贡献恰同。故
$$
     \rho_p=\pm\big(r[z]C_p(P,N)+c_1(0)\operatorname{ch}_p(H)\big).
$$
末项代数，所得首项代数。将归约中每次光滑修改推回即证 (1)。整条论证无须对相对插入迹先验假设贝蒂有理性。
