# U57：有限行伸缩的两侧 Schur 势与 $p=8/3$ 上界

**结论。** 若 $T$ 有两块行及任意有限块列、各槽为相容有限复矩形矩阵，则
$$
               \|T\|_{8/3}\le\|C_{8/3}(T)\|_{8/3},
 \qquad C_p(T)_{ij}=\|T_{ij}\|_p .
$$
这是经典证明，使用 [U56](U56-all-spectrum-conditional-exclusion.md) 的条件排除，另附可直接重放的整数多项式证书。没有使用谱窗或临近 $3$ 的非有效邻域，未形式化；此处只断言这个指数，不断言 MI-01 全部指数。

## 1. 所需伸缩判据

设 $A\succeq0$ 作用在两个有限维空间的正交和上，$H\succ0$ 为二阶矩阵，$H_{12}\ne0$。以 $P$ 同时表示第一块行投影和标量第一坐标投影，取 $D_x=\sqrt x P+I-P$，$s=4/3$。我们证明
$$
 \left.
 \begin{aligned}
 \operatorname{tr}(D_x A^3D_x)^s&\le \operatorname{tr}(D_x H^3D_x)^s
                         &&(x>0),\\
 \operatorname{tr}A^4&=\operatorname{tr}H^4
 \end{aligned}\right\}
 \quad\Longrightarrow\quad
 \mathcal W(A)\ge\mathcal W(H),\qquad
 \mathcal W(R)=\|P R^2(I-P)\|_2^2.                                \tag{1}
$$
这里 $\|\cdot\|_2$ 是 Hilbert–Schmidt 范数。伸缩条件交换两行后仍成立，因可取 $1/x$ 并整体乘 $x^s$。同除 $A,H$ 以 $\lambda_{\max}(H)$ 后，记 $H$ 两特征值为 $1,t$，$0<t<1$，并放
$$
       r=t^2,\quad Y=A^2,\quad Y_0=H^2 .
$$
换行使 $Y_0$ 在第一轴的谱分布为 $\nu_0=w\delta_1+(1-w)\delta_r$，$0<w\le1/2$；第二轴权为 $1-w$。两行的一次矩分别为
$u=w+(1-w)r,\ v=1+r-u$。在 $x=1$ 取一阶导数得
$$
                   \operatorname{tr}P Y^2=\operatorname{tr}P Y_0^2=:M.
 \tag{2}
$$
一阶导数为 $s\operatorname{tr}P Y^2$，奇异 $A$ 也适用：$D_x A^3D_x$ 的非零谱等于 $A^{3/2}D_x^2 A^{3/2}$ 在固定支撑上的正谱。第二行也有对应的 (2)。

## 2. 从有限伸缩得到行压缩凸势

在任一行内取 $PYP$ 的正交谱基（本节以 $P$ 表示所选行），记各单位基向量对 $Y$ 的谱分布为 $\nu_i$，对应标量分布为 $\nu_*$，其在 $1$ 的权为 $\omega=w$ 或 $1-w$。对 $-1<c<\infty,\ c\ne0$ 定义
$$
  k_\nu(\xi)=\int\frac{x^{3/2}}{\xi+x^{3/2}}\,d\nu(x),\qquad
  V_c(\nu)=\int_0^\infty \xi^{s-1}
            [c k_\nu(\xi)-\log(1+c k_\nu(\xi))]\,d\xi.
$$
则 $V_c$ 对概率权凸，对谱自变量二次齐次，且
$$
                         \sum_i V_c(\nu_i)\le V_c(\nu_*).            \tag{3}
$$
事实上对 $B\succeq0$，$\operatorname{tr} B^s$ 等于正常数乘
$\int_0^\infty\xi^{s-1}\operatorname{tr}[B/\xi-\log(I+B/\xi)]\,d\xi$，由逐谱伸缩即得。代 $B=Y^{3/2}$，把 $B$ 变成 $B^{1/2}(I+cP)B^{1/2}$，减去常数及关于 $c$ 的一次项。用行列式引理，余式等于同一正常数乘
$$
 \int_0^\infty \xi^{s-1}\operatorname{tr}_{P}
       [cK_\xi-\log(I+c K_\xi)]\,d\xi,
 \qquad K_\xi=P B(\xi+B)^{-1}P\big|_{\operatorname{ran}P}.
$$
一次项恰为 $cs\operatorname{tr}P Y^2$，由 (2) 在两侧抵消。因 (1) 的假设及 $\xi$ 每层的标量对角 Jensen，得到 (3)。零端 $K_\xi\in[0,I]$，$c>-1$；无穷端余式为 $O(\xi^{-2})$。所有分布只需有限支撑，凸势的一阶变分也可在支撑并集上逐项计算。

记 $T_0=t^3,\ D=\omega+(1-\omega)T_0$，$e=(\sqrt{\omega},\sqrt{(1-\omega)T_0})^T$。则
$$
 \frac{k_{\nu_*}(\xi)}{1+c k_{\nu_*}(\xi)}
   =e^*(\xi I+\operatorname{diag}(1,T_0)+c ee^*)^{-1}e
   =\frac{D\xi+T_0}{(\xi+L^3)(\xi+y^3)} .
$$
这里 $L^3>y^3>0$ 是该秩一修改阵的特征值。取 $c>0$ 时 $L>1>y>t$；$-1<c<0$ 时 $1>L>t>y>0$。反过来，满足相应次序的 $L,y$ 定出
$$
 1+c=\frac{L^3 y^3}{T_0},\qquad
 \omega=\frac{T_0(L^3-1)(1-y^3)}{(1-T_0)(L^3 y^3-T_0)},             \tag{4}
$$
由迹和行列式核验。定义
$$
 \alpha=|(L^3-1)(L^3-T_0)|,\qquad
 \beta=|(1-y^3)(y^3-T_0)|,\qquad
 g_j(x)=\frac{x^{3/2}}{x+j\sqrt x+j^2},\qquad f=\alpha g_L+\beta g_y.
$$
将 $V_c$ 乘一个正常数得到 $U$，可使其在 $\nu_*$ 的一阶变分恰为 $f$。确实对 $k$ 微分得 $c^2 k/(1+ck)$，上面两个分式残数之比即 $\alpha:\beta$，均正。对 $\xi$ 积分时
$\int_0^\infty \xi^{s-1} x^{3/2}/[(\xi+x^{3/2})(\xi+j^3)]\,d\xi$ 是与 $j$ 无关的正常数乘 $g_j(x)$：分式相减后用
$\int_0^\infty \xi^{s-2}d/(\xi+d)\,d\xi=\mathrm{const}\ d^{s-1}$。
重合参数用连续性，$x=0$ 时为零。

## 3. 同一交叉块给两侧共同的 Schur 亏量

回到第一行，按所取两行谱基写
$$
 Y=\begin{pmatrix}\operatorname{diag}(u_i)&K\\K^*&\operatorname{diag}(v_j)\end{pmatrix}.
$$
记 $m_k(\nu)=\int x^k\,d\nu$。对于 $d>0$ 定义
$$
 B_d(\nu)=(1+d)m_1-\left[\int\frac{d\nu(x)}{x+d m_1}\right]^{-1}
 \quad(m_1>0),\qquad B_d(\delta_0)=0 .
$$
注意 $u_i=m_1(\nu_i)$。当 $u_i>0$，把 $Y+d u_i I$ 对第 $i$ 坐标作 Schur 补，即得
$$
 B_d(\nu_i)=K_{i:}\big[(Y|_{i^\perp}+d u_i I)^{-1}\big]_{22}K_{i:}^*
     \ge\sum_j\frac{|K_{ij}|^2}{v_j+d u_i}.
$$
这里 $Y|_{i^\perp}$ 是删去该向量的主压缩；第二行逆的主块不小于该行主块之逆，仍由 Schur 补。若 $u_i=0$ 则 $K_{i:}=0$，相应边直接略去，$v_j=0$ 同理。标量二阶端有等式。给两行选正移位 $a,b$，使
$$
                   ab\le uv,\qquad d=a/u,\quad d'=b/v.
$$
置 $\mu=(a+v)^2,\ \mu'=(b+u)^2,\ L_* =u(a+v)+v(b+u)$。用 $\nu'_j$ 表示第二行谱分布，则
$$
 \mu\sum_i u_i B_d(\nu_i)+\mu'\sum_j v_j B_{d'}(\nu'_j)
               \ge L_*\mathcal W(A).                                 \tag{5}
$$
因为每条非零边上 $R=v_j/u_i$ 贡献的系数至少
$\mu/(d+R)+\mu'R/(1+d'R)$。其导数符号为
$(b+u)(d+R)-(a+v)(1+d'R)=(u-ab/v)(R-v/u)$，
在 $R=v/u$ 处取最小值 $L_*$；$ab=uv$ 时恒等。对 $Y_0$，(5) 取等。

## 4. 只需两组有理函数的双节点证书

本节在单行中使用记号 $u,v,a,\mu$；第二行则交换 $u,v$，并换 $a$ 为 $b$。从第 2 节的 $f$ 算
$$
 p_1=f'(1),\quad p_r=f'(r),\quad
 q_0=\frac{2(f(1)-f(r))/(1-r)-p_1-p_r}{(1-r)^2},
$$
$$
 F_2=\frac{p_r-p_1}{2(1-r)}+\frac{1+r+2a}2 q_0,\quad
 F_1=-p_1-q_0(r+a)^2-2F_2,\quad
 E=-f(1)-F_1-F_2+q_0(r+a)^2(1+a).
$$
所需条件是
$$
 q_0>0,\qquad
 \Pi(x):=f(x)+F_1 x+F_2 x^2+E-\frac{q_0(1+a)^2(r+a)^2}{x+a}
                        \ge0\quad (x\ge0).                           \tag{6}
$$
定义即保证 $\Pi,\Pi'$ 在 $r,1$ 同时消失。下节将独立验证 (6) 的全域选参。

设 $\theta=u/q_0,\ M_0=(a+v)/[(1+a)(r+a)]$，
$J_0=\omega/(1+a)^2+(1-\omega)/(r+a)^2$。记
$$
 C_0=2(u+a)-1/M_0-aJ_0/M_0^2,\qquad
 \lambda=(-\theta F_1-\mu C_0)/(2u).
$$
组装二次齐次量
$$
 \mathcal E(\nu)=\theta U(\nu)-\lambda m_1(\nu)^2+
              \theta F_2 m_2(\nu)-\mu m_1(\nu)B_d(\nu).
$$
其在 $\nu_*$ 的一阶变分加常数 $\theta E$ 即 $\theta\Pi$：$m_1 B_d$ 的变分为
$C_0 x+u/[M_0^2(x+a)]$。由于双零，沿谱值同比伸缩求导给
$2\mathcal E(\nu_*)=\theta\int x\Pi'(x)\,d\nu_*(x)=0$。
对任一非零谱分布，先按齐次性缩放到 $m_1=u$。在该等一次矩的概率集上 $\mathcal E$ 凸，因为 $U$ 凸，而 $m_1 B_d$ 是常数减正倍数的线性泛函倒数。故
$\mathcal E(\nu)\ge\theta\int\Pi\,d\nu\ge0$。零分布也显然成立。

对两行分别如此作，第二行量加撇号。利用
$\sum u_i^2=M-\mathcal W(A)$、(2)–(3) 及 (5)，相减得
$$
 0\le\sum_i\mathcal E(\nu_i)+\sum_j\mathcal E'(\nu'_j)
   \le (\lambda+\lambda'-L_*)[\mathcal W(A)-\mathcal W(H)].          \tag{7}
$$
确实右边是以两行 $U$ 的标量上界代入、Schur 合量用下界代入后，减去等于零的标量两行值。注意 $L_*$ 前的负号。代入 $C_0$，化简为
$$
 \lambda-u(a+v)
    =\frac{p_r-rp_1}{2q_0(1-r)}
      +u(1+r)-\frac{r^2+4r+1}{2}+\frac{r(1+r)}{2u}.
$$
首项严格正：对每个 $g_j$，
$g_j'(z^2)/z=(z^2+2zj+3j^2)/(2(z^2+zj+j^2)^2)$
随 $z>0$ 严格减，所以 $p_r\ge t p_1>r p_1$。两行其余项相加为 $r(1+r)^2/(2uv)-2r\ge0$。故 (7) 即推出 (1)。

## 5. 两个参数图覆盖全部内域

**图 A。** 任意 $0<t<1,\ 0<\omega<1$，可取 $a=2/5,\ L=11/10$。由 (4) 右边在 $y=t,1$ 依次取 $1,0$，可在 $t<y<1$ 选到所需权，置 $y=t+(1-t)Y'$。用 $(X',Y')=(t,Y')\in(0,1)^2$ 作图 A 的参数。若 $uv\ge4/25$，则两行都用图 A 即可。

**图 B。** 若 $uv<4/25$，第一行仍用图 A，第二行取 $b=5uv/2$，令
$$
 L=(17/20)X',\quad m=Y',\quad t=\tfrac23 m L^2,\quad y=mt,\qquad
 w=\frac{(L^3-t^3)(1-m^3)}{(1-L^3m^3)(1-t^3)}.                       \tag{8}
$$
这里 $0<X',Y'<1$，故 $0<y<t<L<1$，末式恰是 (4) 的 $1-\omega$。说明覆盖性：$uv=r+w(1-w)(1-r)^2\ge r$，且 $uv=(w+(1-w)r)(1-w+wr)\ge w(1-w)$，故 $t<2/5,\ w<1/5$。固定 $t$，让 $L$ 从 $\sqrt{3t/2}$ 增到 $17/20$，取 $m=3t/(2L^2)$。末式连续，起点为零，终点因 $m<5/6$ 至少为
$$
 \big[(17/20)^3-(2/5)^3\big]\big[1-(5/6)^3\big]>1/5.
$$
所以所需 $L,m$ 可严格在内部取得；$ab=uv$ 正合 (5)。以上两图均不需任何固定的正下限。

**精确证书。** [check_U57.py](check_U57.py) 对每图计算 (6)。这里给出复核细节。记 $x=z^2$，$d_j(z)=z^2+jz+j^2$。按 $f$ 中的单项 $g_j$ 分别用第 4 节定义算 $q_j,F_{2j},\Pi_j$。则
$$
 P_j(z)=\frac{\Pi_j(z^2)(z^2+a)d_j(z)}{(z-1)^2(z-t)^2}
$$
是四次以下的多项式，因两个双零。图 B 在此用 $a=b$ 表示该行移位。令
$$
 P(z)=\alpha P_L(z)d_y(z)+\beta P_y(z)d_L(z).
$$
证书检查图 A 的 $q_0$ 与 $P(z)$ 的七个系数，图 B 的 $q_0$ 与 $(z+L)P(z)$ 的八个系数在开参数方形上全都严格正。因 $z+L>0$，这足以得到 (6)，包括 $x=0$。

具体地，单极点用正因子 $T_j=2(1+t)^3(t^2+tj+j^2)^2(1+j+j^2)^2$ 清 $q_j$ 分母；写 $a=N/D_*$，图 A 取 $N=2,D_*=5$，图 B 将 (8) 写成 $w=B/C$，取 $N=5(Cu)(Cv),D_*=2C^2$。再乘 $2(1-r)D_*t^3$ 清 $P_j$ 的其余分母。脚本的 `check_identities` 直接重建 $q_j$、$P_j$ 的定义并比对恒等式（对移位次数至多三，故四个值足够），也检查第 4 节的 $\lambda$ 化简。最后把每个已清分母的双变量多项式 $F$，按各自次数 $(n,m)$ 作变换
$$
            (1+X)^n(1+Y)^m F\big(X/(1+X),Y/(1+Y)\big).
$$
系数为原系数经两次二项式展开的整数线性组合；逐式清正有理分母。程序逐个核验全部 **41,734** 个系数非负且每个多项式至少一个严格正。最高双次数为 $(84,57)$。这不是数值网格。复现：`python3 -I check_U57.py`，启用断言，Python 3 与 SymPy。

## 6. 回到任意块列

若原上界有违例，固定该表的两个有限输出维数，允许任意有限列数、任意相容列宽，按 [G04](G04-global-extremal-pencils.md) §1 有全局极值 $\gamma>1$。取
$V=C_{8/3}(T),\ S=VV^T,\ Q=TT^*,\ \|S\|_s=1,\ \|Q\|_s=\gamma$。
零交叉时逐行三角即给比较；$S$ 秩一时所有非零列比例相同，也有
$\|Q\|_s\le\sum_j\|T_{:j}T_{:j}^*\|_s\le\sum_j\|v_j\|_2^2=\|S\|_s$
（对列的右 Gram 用三角）。故 $H=S^{1/3}\succ0,\ H_{12}\ne0$。取 $A=(Q/\gamma)^{1/3}$，逐行变换 $D_x T$ 的压缩恰为 $D_x V$，由全局最优性除以 $\gamma^s$ 直接得到 (1) 的假设。因此 $\mathcal W(A)\ge\mathcal W(H)$，与 [U56](U56-all-spectrum-conditional-exclusion.md) 矛盾。

这里没有对 $A$ 或槽本身求逆；零槽、零谱、退化行支撑已如上处理。参数 $t,w$ 可任意接近零而不取极限，证书对整个内域统一成立。
