# L02：一条聚合行支持一维时的完整下界

**结论（经典证明，非 Lean）。** 对任意兼容复矩形块、任意有限列数，若 $[A_1\ \cdots\ A_N]$ 或 $[B_1\ \cdots\ B_N]$ 的秩至多一，则
$$
 \|T\|_p\ge \|C_p(T)\|_p\qquad(1\le p\le 2).
$$
不假定各列符号、第二行的秩、可交换性或配对。该结论不处理两条聚合行都至少二维的情形；不依赖 U01、已报道的区间证明或 Ma 配对定理。不主张优先权。

## 1. 未正则化的最坏点

只需证 $1<p<2$，再取连续极限。交换两行和压到行支持后设上行一维；上行全零时为一行反三角不等式。沿用 [L01](L01-positive-signed-span.md) 的 $F_j,A_j,B_j,a_j,b_j,c_j,C,S,Q$，但本篇**不用**正则化，设
$$
 s=p/2,\qquad r=s/(1-s)=p/(2-p)>1,\qquad r+1=1/(1-s).
$$
若有严格违例，固定一维上行及给定的下行尺寸，在任意有限列数、任意相容列宽中取
$$
 \lambda=\min_{T\ne0}\frac{\operatorname{tr}Q^s}{\operatorname{tr}S^s}<1.
$$
L01 §2 的凹性消列及紧性在 $\varepsilon=0$ 同样有效。可补零、加任意新列；若下行有未用方向，压掉后仍是较小尺寸的全局最小者（任何改进均可补回原尺寸）。删去零列，记下行支持维数 $n$，$Y=\sum_j B_jB_j^*\succ0$。若 $n=1$，每块为行向量，块范数就是欧氏范数，$Q,S$ 对角元相同且 $|Q_{12}|\le S_{12}$，二特征值定迹凹性直接排除。故 $n\ge2$。

由 L01 §2，$S\succ0,\ S_{12}>0$，令
$$
 Z=Q^{s-1}\quad\text{（支撑取幂，核上为零）},\qquad
 G=\lambda S^{s-1}=\begin{pmatrix}u&-h\\-h&v\end{pmatrix},\quad h>0 .
$$
$\lambda>0$。$GC$ 至少有一正列，即这列两项都严格正：$(GC)(GC)^t=\lambda^2 S^{p-1}$ 非对角元正，而 $c_j^t Gc_j>0$ 排除双负。对于 $a_j>0$ 定义 $\alpha_j=(Gc_j)_1/a_j$，对于 $b_j>0$ 定义 $\beta_j=(Gc_j)_2/b_j$。写 $P_j=B_jB_j^*$。逐块 Euler 式为
$$
 (ZF_j)_1=\alpha_j A_j\quad(a_j>0),\qquad
 (ZF_j)_2=\beta_j b_j^{2-p}P_j^{s-1}B_j\quad(b_j>0). \tag{1}
$$
其因子来自对 $\operatorname{tr}Q^s-\lambda\operatorname{tr}S^s$ 的实线性微分，$P_j$ 负幂也在支撑取值。上槽只是一条行向量，故它的 $p$ 范数即欧氏范数。即使 $Q$ 奇异，直接对 $T$ 微分 $\operatorname{tr}|T|^p$ 仍给 $pZT$，由 Hermitian dilation 和 $|x|^p$ 的连续一阶导数即得。只对被微分的非零槽用 (1)，不对零块套用范数的链式法则。

## 2. 只要全部下槽为正，就有严格的权重缺口

暂设每个 $b_j>0$ 且 $\beta_j>0$。记
$$
 w_j=b_j^2\beta_j^{r+1},\qquad w=\sum_j w_j .
$$
则
$$
 w\le\lambda^{r+1}<1. \tag{2}
$$
事实上 $\beta_j=v-h a_j/b_j\in(0,v]$。设 $g_-<g_+$ 为 $G$ 两个特征值，$0<g_-<v<g_+$。用二次多项式 $L$ 在 $g_-$ 匹配 $t^{r+1}$ 的值和一阶导数、在 $g_+$ 匹配值。三阶导数为正，故 Hermite 余项在 $0<t\le g_+$ 与 $(t-g_-)^2(t-g_+)$ 同号，即 $t^{r+1}\le L(t)$。对 $k=0,1,2$，
$$
 \sum_j b_j^2\beta_j^k=(SG^k)_{22}
$$
分别来自 $CC^t,C(GC)^t,(GC)(GC)^t$ 的右下元，且 $S,G$ 交换。故
$$
 w\le (S L(G))_{22}=(S G^{r+1})_{22}=\lambda^{r+1}.
$$
这一步需要每一列下槽都正，后两节分别证明所需前提。

## 3. 奇异总 Gram：图空间与投影恒等式

若 $Q$ 奇异，因 $Y\succ0$，$\operatorname{rank}Q=n$，其像为某个图空间。写
$$
 U=\binom{g^*}{I_n},\qquad F_j=U B_j,\qquad Q=U Y U^*,\qquad L_0=U^*U=I+gg^* .
$$
其中 $g\ne0$，所有 $b_j>0$。令 $+$ 为一条正列，则 $B_+$ 满行秩。否则取单位 $y\in\ker B_+^*$，添一条零输入坐标，填入 $\sqrt\delta\, U y$。在固定的图支撑上 $Q$ 正定，故分子增加 $O(\delta)$。下槽 $b_+^p$ 增加 $\delta^s$；上槽 $a_+>0$ 且其平方至多增加 $\delta\|g\|^2$。分母因此有严格正的 $\delta^s$ 阶主项，违背极小性。

由 $Q U=U Y L_0$，有 $ZU=UD$，这里 $D=(Y L_0)^{s-1}$ 用相似于正定阵 $L_0^{1/2}Y L_0^{1/2}$ 的函数演算。由 (1) 正列的上槽，$g^* D B_+=\alpha_+ g^* B_+$，故 $g^*D=\alpha_+ g^*$。在正谱上反取幂，得 $g^*Y L_0=\alpha_+^{1/(s-1)}g^*$，所以 $g$ 是 $Y$ 的特征向量。因此 $Y,L_0$ 交换，$D\succ0$。

每个下槽现在满足 $DB_j=\beta_j b_j^{2-p}P_j^{s-1}B_j$，乘 $B_j^*$ 取迹即 $\operatorname{tr} D P_j=\beta_j b_j^2>0$。所以 (2) 适用。上式还表明 $D$ 保持 $P_j$ 的支撑，因 $D$ 自伴，支撑投影 $\Pi_j$ 与 $D$ 交换。在支撑上反取幂，
$$
 P_j=w_j D^{-(r+1)}\Pi_j.
$$
求和并用 $D^{-(r+1)}=YL_0$，得到 $L_0^{-1}=\sum_j w_j\Pi_j\preceq w I$。但 $n>1$，在 $g^\perp$ 上左端为单位，矛盾。

## 4. 正定总 Gram：排除下行非正槽，包括纯轴

只剩 $Q\succ0$。对任意新列 $F=\binom{A}{B'}$，$a=\|A\|_2,\ b=\|B'\|_p$，追加 $\sqrt\delta F$，再在 $\delta=0$ 处取右导数，得
$$
 \operatorname{tr}ZFF^*\ \ge\ u a^2-2hab+v b^2 . \tag{3}
$$
各原列均取等，因为总和两端相等。写
$$
 Z=\begin{pmatrix}z&k^*\\ k&W_0\end{pmatrix},\quad
 B=W_0^{-1},\ e=B k,\ \kappa=k^*B k,\quad
 d=z-u,\quad b_0=1/v,\quad c_0=h/v,\quad a_0=d-\kappa+h^2/v .
$$
纯上轴测试给 $d\ge0$。纯下轴给 $b_0\ge\|B\|_r$。这里及下文用
$$
 \min_{P\succeq0,\ \|P\|_s=1}\operatorname{tr} D P = \|D^{-1}\|_r^{-1}\qquad(D\succ0).
$$
在 $D$ 的特征基对 $P$ 取对角，$s$ 次幂的对角和不小于 $\operatorname{tr}P^s$，再对 $\sum_i(D_{ii} P_{ii})^s D_{ii}^{-s}$ 用 Hölder 即得，$P$ 取归一化的 $D^{-(r+1)}$ 时等号。

由 $2ab=\inf_{t>0}(ta^2+b^2/t)$，(3) 等价于对每个 $t>0$ 有
$$
 \operatorname{tr} ZFF^* \ge (u-ht)a^2+\beta(t)b^2,\qquad \beta(t)=v-h/t.
$$
对上行向量 $A$ 配方，因 $d+ht>0$，等价于
$$
 \operatorname{tr} D(t)P\ge\beta(t)\|P\|_s\quad(P\succeq0),\qquad
 D(t)=W_0-\frac{kk^*}{d+ht}. \tag{4}
$$
在 $a_j b_j>0$ 的原列取 $t=b_j/a_j$ 时必须同时有 $A_j=-k^*B_j/(d+ht)$ 和 (4) 对 $P_j$ 取等。特别地，正列存在推出 $k\ne0$。取 $t=h/v$ 时 $\beta=0$，故 $D(t)\succeq0$，即 $a_0\ge0$。

**正方向。** $t>h/v$ 时 (4) 迫 $D(t)\succ0$。令
$$
 x=(d+ht-\kappa)^{-1},\qquad
 R(x)=D(t)^{-1}=B+x ee^* .
$$
秩一求逆及 (4) 给
$$
 \|B+xee^*\|_r\le \frac1{\beta(t)}
     = b_0+\frac{c_0^2 x}{1-a_0 x} . \tag{5}
$$
$x$ 遍历 $(0,1/a_0)$，$a_0=0$ 时遍历 $(0,\infty)$。至少一正列在某个内点取等。$r>1$、$B\succ0$、$n>1$、$e\ne0$，故严格三角不等式给
$$
 b_0+\frac{c_0^2x}{1-a_0 x}=\|B+xee^*\|_r
   < \|B\|_r+x\|e\|^2\le b_0+x\|e\|^2,\qquad
 c_0^2<\|e\|^2. \tag{6}
$$
若 $a_0=0$，在 (5) 除以 $x$ 并令 $x\to\infty$，与 (6) 矛盾。因此 $a_0>0$。此时 $D(h/v)\succ0$，$\beta=0$ 的非零接触不可能。

**负方向。** 若某原列 $a_j b_j>0$ 且 $\beta(t)<0$，令 $y=-1/\beta(t)>0$。由秩一 $P$ 测试有 $D(t)-\beta(t)I\succeq0$；若其正定，则对任意 $P\ne0$ 有 $\operatorname{tr}D(t)P>\beta(t)\operatorname{tr}P\ge\beta(t)\|P\|_s$，不能接触。因此它奇异。秩一 Schur 条件给
$$
 d+ht=k^*(W_0+y^{-1}I)^{-1}k
       =\kappa-e^*(B+yI)^{-1}e,\qquad
 ht=h^2/v-c_0^2/(y+b_0).
$$
于是 $c_0^2=(y+b_0)(a_0+e^*(B+yI)^{-1}e)>\|e\|^2$，因为 $b_0\ge\|B\|_r\ge\|B\|_{\rm op}$ 且 $a_0>0$。这与 (6) 矛盾。

**纯轴。** 若 $b_j=0,\ a_j>0$，由 (3) 接触得 $d=0$。这同样给
$c_0^2=b_0(a_0+e^*B^{-1}e)>\|e\|^2$，矛盾。若 $a_j=0,\ b_j>0$，则 $\beta_j=v>0$，保留即可。至此所有 $b_j>0,\ \beta_j>0$，没有假定上槽符号；(2) 适用。

## 5. 三个连续矩阵幂恒等式

令
$$
 W=Z^{-1}=Q^{1-s}=
 \begin{pmatrix}0&0\\0&B\end{pmatrix}
 +\frac1{z-\kappa}\binom{1}{-e}\binom{1}{-e}^{\!*},\qquad
 R_j=B+x_j ee^* ,
$$
其中 $a_j>0$ 时 $x_j$ 由 (5) 在 $t=b_j/a_j$ 给出，$a_j=0$ 时 $x_j=0$。$z-\kappa>0$ 来自 $Z\succ0$。由配方（纯下轴直接相乘），
$$
 (ZF_j)_2=R_j^{-1}B_j.
$$
每个 $B_j$ 都满行秩：若亏秩，在新增右坐标只给该下块填 $\sqrt\delta$ 倍的左零方向。$Q\succ0$ 保证分子增量 $O(\delta)$，正下槽使分母有正的 $\delta^s$ 阶主项，矛盾。由 (1) 消掉 $B_j$，
$$
 R_j^{-1}=\beta_j (P_j/b_j^2)^{s-1},\qquad P_j=w_j R_j^{r+1}.
$$
由 $Q=W^{r+1},\ ZQ=W^r,\ ZQZ=W^{r-1}$，得到
$$
 \begin{aligned}
 (W^{r+1})_{22}&=\sum_j P_j=\sum_j w_j R_j^{r+1},\\
 (W^{r})_{22}&=\sum_j (ZF_j)_2B_j^*=\sum_j w_j R_j^{r},\\
 (W^{r-1})_{22}&=\sum_j (ZF_j)_2(ZF_j)_2^*=\sum_j w_j R_j^{r-1}.
 \end{aligned} \tag{7}
$$

## 6. 秩一扰动的共同链与求积矛盾

取下行单位向量
$$
 f\ \perp\ \operatorname{span}\{e,Be,\ldots,B^{n-2}e\}.
$$
至多 $n-1$ 个向量，**不要求** $e$ 循环。令 $\hat f=(0,f)^t$。利用 $W,R_j$ 的秩一表达式归纳得
$$
 W^k\hat f=(0,B^k f)^t,\qquad R_j^k f=B^k f
 \quad(0\le k\le n-1).
$$
令 $\mu$ 是 $W$ 在 $\hat f$ 的谱测度，$\nu$ 是 $R_j$ 在 $f$ 的谱测度按 $w_j$ 的加权和。对 (7) 左右用 $B^k f$、$B^\ell f$ 测试，$0\le k,\ell\le n-1$，得
$$
 \int t^{r-1+i}\,d\mu=\int t^{r-1+i}\,d\nu,\qquad 0\le i\le 2n,\quad i\in\mathbb Z . \tag{8}
$$
因为 $i=k+\ell+j'$，其中 $j'=0,1,2$，这些整数无间断。

设 $\tau=\lambda_{\min}(W)>0$。在 $(e^*y,y)^t$ 上用 Rayleigh 商，取 $B$ 的最小特征向量 $y$，得 $\tau\le\lambda_{\min}(B)$，而 $R_j\succeq B$。故
$$
 d\tilde\mu=(t-\tau)t^{r-1}d\mu,\qquad d\tilde\nu=(t-\tau)t^{r-1}d\nu
$$
均非负，且由 (8) 匹配 $0,\ldots,2n-1$ 阶矩。$W$ 是 $n+1$ 阶阵，最小谱值 $\tau$ 的原子被消去（原本没有质量也无妨），所以 $\tilde\mu$ 支撑至多 $n$ 点。

取 $g_0(t)=t^{1-r}$。若 $\tilde\mu$ 有 $d_0\ge1$ 个不同支撑点，以次数至多 $2d_0-1$ 的多项式在各点匹配函数及一阶导数。$g_0^{(2d_0)}(t)>0$，Hermite 余项含各节点差的平方，故此多项式在正轴上不超过 $g_0$。对两测度积分并用矩匹配，得 $\int g_0\,d\tilde\mu\le\int g_0\,d\tilde\nu$。若 $d_0=0$，由总质量相等同样成立。换回原测度，
$$
 0\ge\int(t-\tau)\,d(\mu-\nu)
  =(1-w)(\langle f,Bf\rangle-\tau).
$$
由 (2) 和 $\tau\le\lambda_{\min}(B)$，只能 $\langle f,Bf\rangle=\tau$。这迫 $Bf=\tau f$，且 $f\perp e$，所以 $W\hat f=\tau\hat f$、所有 $R_j f=\tau f$。再用 (8) 的 $i=0$ 得 $1=w$，矛盾。证毕。

**边界。** 论证只在一行一维时产生这里所需的共同链长与节点数。不能将一个秩为 $m>1$ 的扰动也按秩一来计数；固定低秩的数值检验不构成原题全证。
