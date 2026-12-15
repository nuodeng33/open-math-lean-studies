# U44：联合指数极值的熵恒等式与逐列比较的反例

**结论。** 上界若有违例，则在固定两行相同的有限输出上限 $N,N$（可先补零）、允许所有列、连同 $p\in[2,4]$ 一起取最大比值，可得到一个 $2<p<4$ 的严格极值，满足
$$
 \boxed{\qquad \log\gamma=\sum_j J_{B,j}-\sum_j J_{A,j}>0 .\qquad} \tag{1}
$$
这里 $\gamma$ 是 **Gram** 范数比；每个 $J$ 均非负，定义见下一节。这只在**联合指数**极值使用，不是说固定 $p$ 的任意极值都满足 (1)。下文给出满足共用盖阵、逐格 Euler、正交叉核与严格混合接触的单列数据，却有 $J_{A,j}<J_{B,j}$。所以不能只靠这几条逐列条件反转 (1)；这不是原题反例。经典证明及[有理区间证书](check_U44.py)，未 Lean。

## 1. 紧性、归一化和熵

若给定反例的两行维度不同，先补零至同一个上限 $N$。取固定输出上限 $N,N$，考虑 $\|T\|_p/\|C_p(T)\|_p$。按 [G04](G04-global-extremal-pencils.md) 的列 Gram 约化，每个 $p$ 的最大值只需三列，列宽可共同固定为两行上限之和并补零。改用 $\|T\|_F=1$ 的紧集，分母总非零，比值关于 $T,p$ 同时连续。$p=2$ 恒等，$p=4$ 的上界由
$\|(\sum_j T_{ij}T_{kj}^*)\|_2\le\sum_j\|T_{ij}\|_4\|T_{kj}\|_4$
平方后按两行指标求和得到。因此若此区间有任何违例，联合最大必严格且在内点。此论证不需外部 $p=3$ 的上界；若采用该端点结果也可只在 $[2,3]$ 取最大。

以下在该点重新缩放至 $\|C_p(T)\|_p=1$，固定 **此时的 $T$** 对指数微分。记
$$
 s=p/2,\quad \kappa=1/(s-1),\quad q=\kappa+1,\quad
 V=(v_{ij})=C_p(T),\quad S=VV^T,\quad Q=TT^*,\quad \gamma=\|Q\|_s,
 \quad A=(Q/\gamma)^{s-1},\quad B=S^{s-1}.
$$
设 $v_j=V_{\cdot j}$，舍零列。对非零格定义
$$
 \rho=A^q,\quad \rho_B=B^q,\quad
 \omega_{ij}=(T_{ij}T_{ij}^*/v_{ij}^2)^s,\quad
 g_{ij}=(Bv_j)_i/v_{ij},\quad m_{ij}=g_{ij}v_{ij}^2 .
$$
$\rho,\rho_B,\omega_{ij}$ 迹皆一，$\sum m_{ij}=1$。写 $\Phi(H)=\operatorname{tr}H\log H$，约定 $0\log0=0$。对非零矩阵 $W$，由固定奇异值直接求导，
$$
 p^2\frac{d}{dp}\log\|W\|_p=\Phi\big((WW^*)^{p/2}/\|W\|_p^p\big).
$$
零奇异值对固定矩阵的指数微分贡献恒零；零格的范数亦恒零。$V$ 可变时 $\log\|V\|_p$ 对非零格 $\log v_{ij}$ 的偏导为 $m_{ij}$，因为在此点 $\|V\|_p=1$，其梯度是 $BV$。矩阵的 $p$ 次范数幂在零奇异值处仍可微；也可由 [G06](G06-common-kernel.md) 得 $S\succ0$。故联合驻点给
$$
 0=p^2\frac d{dp}\log\frac{\|T\|_p}{\|C_p(T)\|_p}
  =\Phi(\rho)-\Phi(\rho_B)-\sum_{ij}m_{ij}\Phi(\omega_{ij}). \tag{2}
$$

## 2. 支撑阵分解和非负余量

在去零支持并按 [U03](U03-square-output-reduction.md) 选宽后，令 $U_j=T_{\cdot j}/\sqrt\gamma$，对每个活动格令
$$
 D_{ij}=\gamma g_{ij}\omega_{ij}^{1/q},\qquad
 J_{A,j}=\operatorname{tr}U_j^*(A\log A)U_j
          -\sum_{i:v_{ij}>0}\operatorname{tr}U_{ij}^*(D_{ij}\log D_{ij})U_{ij}.
$$
标量侧令
$$
 J_{B,j}=v_j^T(B\log B)v_j-\sum_{i:v_{ij}>0}v_{ij}^2 g_{ij}\log g_{ij}.
$$
对混合列，$D_j=\operatorname{diag}(D_{1j},D_{2j})$ 满足
$$
 D_j\succeq A,\qquad D_j U_j=A U_j .
 \tag{3}
$$
这是 G06 (2)(4)：设 $K=A_{12}$，两对角差依次为 $L_j,\ K^*L_j^{-1}K$，且 $U_{1j}=L_j^{-1}KU_{2j}$。标量侧以 $\operatorname{diag}g_j$ 代 $D_j$，其与 $B$ 的差为 $B_{12}\left(\begin{smallmatrix}r&-1\\-1&1/r\end{smallmatrix}\right)$，$r=v_{2j}/v_{1j}>0$，同样成立。

由 $x\log x=\int_0^\infty (x/(1+t)-x/(x+t))\,dt$ 及 (3)，
$$
 J_{A,j}=\int_0^\infty t\,\operatorname{tr}U_j^*
 ((A+tI)^{-1}-(D_j+tI)^{-1})U_j\,dt\ \ge0. \tag{4}
$$
标量侧同理。零谱可按标量式直接取值。纯列只在活动行 $i$ 上取 $D_{ij}=A_{ii}$（由纯列的 Hölder 接触），标量亦取 $g_{ij}=B_{ii}$。此时 (4) 的第一项压缩到该行，第二项只用活动行，仍由逆矩阵的 Schur 补恒等式非负；不可直接声称纯列也有整阵的 (3)。

顺带，严格违例下 $K$ 可逆，故纯列的 (4) 严格正。混合列的 (4) 若取零，每个 $t>0$ 的半正定差都消去 $U_j$，即 $(D_j-A)(D_j+tI)^{-1}U_j=0$。利用核图和可逆格，这要求 $U_{1j}^{-1}D_{1j}U_{1j}=U_{2j}^{-1}D_{2j}U_{2j}$。由极分解，这是说 $g_{1j}=g_{2j}$ 且两格的归一右密度 $(T_{ij}^*T_{ij}/v_{ij}^2)^s$ 相同（取 $q$ 次幂及迹）。反向也成立。$B_{12}>0$ 保证 $g_{1j}=g_{2j}$ 至多对应一个正斜率，因 $S\succ0$，故 $\sum J_{A,j}>0$。

由于 $\sum U_jU_j^*=A^\kappa$，且 $D_{ij}U_{ij}U_{ij}^*=m_{ij}\omega_{ij}$，
$$
 \begin{aligned}
 \sum_j J_{A,j}
 &=q^{-1}\Phi(\rho)-\log\gamma-\sum_{ij}m_{ij}
       (\log g_{ij}+q^{-1}\Phi(\omega_{ij})),\\
 \sum_j J_{B,j}&=q^{-1}\Phi(\rho_B)-\sum_{ij}m_{ij}\log g_{ij}.
 \end{aligned}
$$
合 (2) 即 (1)。特别地 $\log\gamma<\sum J_{B,j}$。

## 3. 不能只由单列盖阵推出 $J_{A,j}\ge J_{B,j}$

仅在本节，齐次的**局部支撑数据**不要求总迹归一。取 $p=8/3,\ s=4/3,\ \kappa=3,\ q=4$，
$$
 B=\begin{pmatrix}1&c\\c&3\end{pmatrix},\quad c=1/5,\quad
 r=3,\quad e=1/250,\quad v=(1,r)^T,\qquad g_1=1+cr,\quad g_2=3+c/r.
$$
取两条模态 $y_1=7/10,\ y_2=3/10$，记
$$
 u=2^{-3/8},\quad v_k'=r y_k^{3/8},\quad
 d_1=g_1\,2^{-1/4},\quad d_{2k}=g_2 y_k^{1/4},\quad w=r(c+e)/2.
$$
第一行块为 $U_1=uI$，第二行块 $U_2=\operatorname{diag}(v_1',v_2')$，正好有范数列 $v$。两行间按相同下标配对，取
$$
 A_k=\operatorname{diag}(d_1,d_{2k})
        -w\begin{pmatrix}1/u\\-1/v_k'\end{pmatrix}
            \begin{pmatrix}1/u&-1/v_k'\end{pmatrix}.
$$
这给 $A=A_1\oplus A_2$（按配对次序），全部谱位于 $[1/2,4]$，见证书。对角的 $D$ 用 $d_1,d_{2k}$。于是 (3) 和局部形状公式在 $\gamma=1$ 的尺度下均成立。交叉块可逆，局部归一交叉迹为 $2w/r=c+e>c$。

**这确实是对全部试探列的盖，不只是一阶驻点。** 对 $z>0$ 定义
$$
 h=\frac{cz+re}{r(c+e)},\qquad
 d_1(z)=2^{-1/4}(1+cz),\quad
 d_{2k}(z)=y_k^{1/4}\left(g_2+\frac{\Delta}{y_k}\right),
 \qquad
 \Delta=\frac{c(c+e)(r-z)}{2r(cz+re)}.
$$
逐个 $k$，$\operatorname{diag}(d_1(z),d_{2k}(z))-A_k$ 的两对角元是 $wh/u^2,\ w/(h(v_k')^2)$，非对角元 $-w/(uv_k')$，故半正定。第一行盖的 Schatten 四范数恰为 $1+cz$；第二行至多 $3+c/z$，因为
$$
 (3+c/z)^4-\sum_k y_k(g_2+\Delta/y_k)^4
 =\frac{(z-3)^2 P(z)}{17364375\,z^4(50z+3)^4},
$$
其中 $P$ 按低次到高次的系数为
$$
 (250047,31839318,1775694879,56695323384,
     762536088225,4579520780850,10489976890625).
$$
所以任意宽度试探列 $W$ 的两块范数为 $a,b$ 时，由 Hölder 后对 $z$ 取下确界，
$$
 \operatorname{tr}W^* A W
 \le\inf_{z>0}\big((1+cz)a^2+(3+c/z)b^2\big)=(a,b)B(a,b)^T .
$$
对本列在 $z=r$ 取等。有效盖与接触均允许整体同比缩放。若要另置任意 $\gamma>1$，可把 $A,D$ 同乘 $\gamma$、测试列 $U$ 除以 $\sqrt\gamma$，用原始列 $T=\sqrt\gamma U$ 记范数，(4) 不变；这一步不产生总极值。

**严格逆向。** 用 §2 定义求该列两余量，
$$
 -811\cdot10^{-6}< J_{A,j}-J_{B,j}< -810\cdot10^{-6}.
$$
[脚本](check_U44.py) 以标准库整数与分数核验多项式恒等式，并以分母 $10^{32}$ 的向外舍入区间作平方根、二阶谱投影和对数。对 $1/2\le t\le4$，取 $x=(t-1)/(t+1)$，截取 $2\sum_{j=0}^{35}x^{2j+1}/(2j+1)$，绝对余项至多 $2(3/5)^{73}/(73(1-9/25))$。运行方式：在同目录执行 `python3 check_U44.py`（不使用浮点断言）。

**逻辑边界。** 该例没有要求 $\sum U_jU_j^*=A^\kappa$ 或 $\sum v_jv_j^T=B^\kappa$，更不是联合指数驻点。它只否定逐列盖、欧拉与正交叉单独足够证明余量比较。要据 (1) 推出矛盾，仍须利用所有列在同一总 Gram 上的相容性。
