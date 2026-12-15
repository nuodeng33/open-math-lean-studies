# L08o：从 $3/2$ 向上打开一个实指数区间

**定理。** 存在绝对常数 $\eta>0$，使每个固定 $3/2\le p\le3/2+\eta$ 和 $0<\delta\le1$ 都有 $\epsilon(p,\delta)>0$ 满足：

对任意有限相容的两块行、任意多块列的复矩形表 $T$，令 $C_{\rm orig}=(\|T_{ij}\|_p)$，真梯度为 $V=J_p(C_{\rm orig})$。若 $V$ 的两行非零、欧氏长度比在 $[\delta,\delta^{-1}]$ 且行余弦至多 $\epsilon(p,\delta)$，则
$$
                         \|T\|_p\ge\|C_{\rm orig}\|_p .
$$
同样可把两条标量条件施于 $C_{\rm orig}$，余弦阈值容许改变。**$\eta$ 不依赖于行比下限；余弦阈值仍可依赖于它和 $p$。** 不限制秩、列数、正斜率分散、梯度符号或原零槽。未给 $\eta$ 的数值，也未覆盖整个低指数区间或远离正交情形。经典证明，未 Lean，未主张首创。

使用 [L08n](L08n-common-negative-disintegration.md) 的标量分配及共同负试探。关键不是在不同维数下把 Schatten 范数按指数比较，而是每个指数都用**自己的**幂和余量；只扰动标量的齐次核及其一阶补偿。

## 1. 只在主式上要求指数一致

记 $K=2/(q-2),\ t=K+1,\ q=p/(p-1)$；于是 $p=2(K+1)/(K+2)$。先限 $2\le K\le5/2$。记
$$
 G_K(a)=\frac{a^K-1}{a-1},\quad H_K(a)=a^K/G_K(a),\quad
 \omega_{a,K}=aG_K'(a)/G_K(a).
$$
沿用 [L13f](L13f-net-negative-shorter-row.md) §1 和 L08n (3)–(4)；$J_{a,K}$ 包括核及两项迹补偿。若两组净质量非负用 L13；否则换行使净负为 $-n$，令 $p_0=1+n$，
$$
 \sigma_K=n/H_K(a),\qquad Z_K=aG_K(a)p_0,\qquad
 \sum\pi_j/z_j\le (1+O(k^2))/Z_K,\quad n\sigma_K-O(k^2)\le v_{\rm act}\le n .
 \tag{1}
$$
$a=A/B$。当 $a\ge1$ 用 L13f。若 $a\le1/8$，由 $G_K(a)\le8/7$ 和 $n\le a^K/G_K(a)+O(k^2)$ 有 $Z_K<1/(K-1)$（$k$ 足够小），用 [L13g](L13g-transposed-saddle-harmonic.md)。所以只需 $1/8\le a\le1$。这两侧引用的原下界只须对固定 $p,\delta$ 成立；以下使指数窗独立于 $\delta$ 的关键在于中段 $a$ 已在绝对紧集内。

记录下文需要的一致性。主式只涉及 $P,Q\succeq0$、任意同阶 $C$、正弱槽 $N_j$ 和试探 $D$，不含真实主槽和高阶迹余差。记
$$
 \mathcal L=\mathcal D+b_X(D^*)+K_Y(D^*)+
                  \sum\pi_j[z_j K_X(N_j)+b_Y(N_j)]
$$
如 L08n (4)，在选定规范下读取。以下常数均可在 $2\le K\le5/2$ 上统一，所称参数紧集均固定。

* **通用余量。** L08g (3) 的两谱比较按 $x+y=1$ 归一，除以 $(x-y)^2$ 后在对角取二阶极限；连续正比值及 Clarkson 给统一常数。L08c (2) 的余差和准三角同样一致。具体地，沿 Hermitian 膨胀微分，$|u|^q$ 的梯度差商在 $|u|+|v|=1$ 上一致可比于 $1$；L08 (7) 的改权用 $0<q-2\le1$ 的幂及 Hölder。沿线积分得上界，左右 Gram 凸性和中点 Clarkson 给下界；$q$ 和 $t$ 都在 $(2,\infty)$ 的固定紧区间内。所有权的等价和 Young 吸收均无维数或最小非零谱常数。
* **内区虚拟组。** L08n (5) 的组估计对任意固定正紧行比、$s$ 在 $(0,1)$ 的紧子集内一致成立，条件仍取单列 $z_j\ge Z_i$ 或组均谐变量 $v_i\le1/Z_i$ 且 $1/Z_i\ge4$。这里 $n_i=s H_K(a_i)$，$Z_i=a_iG_K(a_i)(1+n_i)$。核对一致性如下。[L13e](L13e-stieltjes-transfer.md) (1) 本身对 $t,u,\sigma$ 紧集一致；单列转置后的参数仍在紧集（$a_i<1$ 时 $1-s(1-a_i)>0$ 有统一下界）。L13f (6) 入口的正余量和 L08h (6) 的分裂下界由紧性统一，特别 $1+r_j$ 和 $d_j/(x+y)$ 一致离零。L13f (8)–(12) 只用这几个下界、上列通用余量和 $x+y=1$ 上的标量比较；在 (12) 逆阵界、(14) 配对吸收中分别有 $n_i,s,1-s$ 的正下界。L13g 的谐切线系数条件由 $4>K-1$ 确保；其 (2) 中 $Z_i$ 为正紧，(4)–(8) 只另用正紧参数的幂、逆、连续齐次差商以及通用余量。单列 $z_j\ge Z_i$ 时多出的 $(z_j-Z_i)K_X(N_j)$ 全部保留，故常数不依赖 $z_j$ 上界。这些都在使用真实测试阵半正定性之前；不会要求虚拟组是某个真实表的参数。
* **端区主式。** [L13d](L13d-signed-zero-neighborhood.md) 对 $n$ 离零时，只要 $n-v_{\rm act}$ 充分小，其主式吸收阈值可以统一。其 (4) 的严格切线余量在 $w=1$ 用严格二阶差，$w=0$ 用严格值，在无穷端用 $d_*\gtrsim w$ 和 $g_\sigma(aw)\gtrsim w^{K-1}$；其余为紧集，参数 $K$ 亦在紧集内。严格入口、按幂平均所得 (5)、锚列选择和 (7)–(9) 因此一致；只用 (9) 中不带 $k^{t-2}$ 的部分。该稿 §4 的变差乘子在两端的对数导数分别由 $O(w^{K/2})$、$O(w^{-K/2})$ 控制，常数在 $n$ 离零时一致；故 (10) 一致。这给 $n-v_{\rm act}$ 的统一吸收阈值。由 (1) 容许 $\sigma_K$ 超过 $1$ 的 $O(k^2)$ 偏差。
* **$n$ 小。** 不需要将上述乘子界推到 $n=0$。先看
$$
 \mathcal E_0=J_{a,K}+\sum\pi_j[z_j K_X(N_j)+L_E(N_j)] .
$$
其谐预算由 (1) 已足够。直接用 L13d (4)–(9) 的 $n=0$ 版：取 $\sigma=0,\ p_0=1,\ \widetilde L=L,\ \Gamma=y^{K/2}/L$，完全删去 $D$ 和负槽乘子。此时同一严格切线存在，$L\Gamma^2\lesssim y$，故仍有统一的
$\mathcal D+\sum\pi_j[z_jK_X(N_j)+b_Y(N_j)]\lesssim\mathcal E_0$。
在该规范下取 $D^*=X$，则 $b_X(D^*)=0,\ K_Y(D^*)\lesssim\mathcal D$。由 L08n §3 和 L13 (6) 证明中 $L_E(Y)-L_G(X)$ 的双谱抵消，
$$
 \mathcal E-\mathcal E_0
 = n\sum\pi_j[z_jK_X(N_j)+L_E(N_j)-L_G(X)]
        +v_{\rm act}K_Y(X)\ge -O(n)\mathcal D .
$$
所以小 $n$ 的吸收阈值也可统一。

以上只为**主式常数**取一致性。每个固定 $K$ 可另取足够小的 $k$ 处理 (1) 中的误差及真实余项。据此，中段仅需
$$
                   a\in[1/8,1],\quad c\le\sigma_K\le1-c
 \tag{2}
$$
的绝对紧集，其中 $c>0$ 可固定，与 $\delta$ 无关。

## 2. 虚拟参数只改行比，不改负试探

置 $\epsilon=K-2$。在 (2) 上保持 $a,n,p_0$ 不变，定义
$\sigma_2=n/H_2(a)$。取 $\epsilon$ 足够小，则 $\sigma_2$ 在 $(0,1)$ 的绝对紧子集内。还因 $G_K(a)/a^K=(1-a^{-K})/(a-1)$ 随 $K$ 递增，$\sigma_2\le\sigma_K,\ Z_2\le Z_K$。先将全部 $z_j$ 放大 $1+O(k^2)$，消去 (1) 的谐预算误差，故它们满足 L08n §1 在 $K=2$ 所需的预算。

先固定组均谐变量的上界 $B_*$，每组或为单列或组均值至少为 $4$。按 L08n (1) 取 $s,w_i,a_i,n_i,p_i,Z_i$；此处暂以原符号 $a_i,Z_i$ 表示**二阶分配参数**。为每组求正数 $A_i$，使
$$
 H_K(A_i)=H_2(a_i),\qquad n_i=s H_K(A_i),\quad
 Z_i'=A_i G_K(A_i)p_i .
$$
因为 $H_K$ 的对数弹性为 $K-\omega_{a,K}\ge1$（由 $G_K$ 的积分式），且 $H_K$ 从零增至无穷，这有唯一解，$A_i=a_i+O_{B_*}(\epsilon)$，$Z_i'/Z_i=1+O_{B_*}(\epsilon)$。将主式中全部 $z_j$ 再统一放大 $1+C_{B_*}\epsilon$，足以使组谐均值不超过 $1/Z_i'$。多列组原有 $1/Z_i\ge4$，故若需保留字面上的 $4$ 可在初分组时取大于 $5$ 的门槛，以下取此选择。虚拟参数 $A_i$ 为正紧集。

这时各组在**实际 $K$** 下满足上节组估计。因为 $n_i,w_i,s$ 全不变，仍有共同负试探 $D$，且
$$
         \sum w_i n_i=n,\qquad ns\le n\sigma_2\le n\sigma_K .
$$
令 $E=\sum w_i\mathcal E_i$，其中 $\mathcal E_i$ 取 $J_{A_i,K}$ 和已放大的正斜率。按 L08n §3 由共同 $C$ 对齐各组酉规范即得 $\mathcal L\lesssim_{B_*} E$。对齐只需 $W_i C_i=C_{i_0}$ 及
$c_0 b_Y(W_iY)=\|(W_i-I)Q^{t/2}\|_2^2$，对全部这些实指数都精确成立。

## 3. 核的一阶补偿不能省略

记 $\ell_{a,K}$ 如 L08n (3)，并令
$$
 D(x,y)=\ell_{a,K}(x,y)-\sum w_i \ell_{A_i,K}(x,y),\qquad
 d=\omega_{a,K}-\sum w_i\omega_{A_i,K}.
$$
此节 $D(x,y)$ 为标量核差，不指负槽试探矩阵。由 L08n (1)，在 $K=2,\ A_i=a_i$ 时两者都为零。虽在实指数不再精确配齐，仍有
$$
 \begin{aligned}
 |d|&\lesssim_{B_*}\epsilon,\\
 |D(x,y)|&\lesssim_{B_*}\epsilon |x-y|(x+y)^{K-2},\\
 |D(x,y)y^2-d(x^t-y^t)/t|
       &\lesssim_{B_*}\epsilon (x-y)^2(x+y)^{K-1}.
 \end{aligned}\tag{3}
$$
证明：归一 $x+y=1$。用
$$
 \ell_{a,K}(x,y)=
   \frac{K}{G_K(a)}\int_0^1 ((1-u)y+u a x)^{K-1}\,du ,
$$
核及其对 $a,K$ 的一阶导一致有界，包括轴点（$w^{K-1}\log w$ 在零处延拓）。在 $x=y$ 附近另可对 $x,y$ 微分至少两次且保持该结论。所以差及对角邻域内的两阶导为 $O_{B_*}(\epsilon)$。又 $D(y,y)=0$，$\partial_x D(y,y)=d y^{K-2}$，故第三行值和一次项同时为零。归一后用 Taylor，再用各自真实次数还原，即得 (3)。

写两谱基重叠矩阵为 $I_{xy}$，将 $C_{xy}=y I_{xy}+(C-Q)_{xy}$ 代入主式的核差。取模后，常量项由 (3) 末行，平方项由第二行，交叉项用两者的尺度及 Cauchy–Schwarz，给出
$$
 \begin{aligned}
 \left|J_{a,K}-\sum w_i J_{A_i,K}\right|
 &=\left|\sum D(x,y)|C_{xy}|^2
             -\frac d t\sum (x^t-y^t)|I_{xy}|^2\right|\\
 &\lesssim_{B_*}\epsilon
   \big(\|P^{t/2}-Q^{t/2}\|_2^2+\|C-Q\|_*^2\big).
 \end{aligned}\tag{4}
$$
星权为 $(x+y)^{K-1}$，双零格为零。这正是相对补偿；若把两项迹各自估计成 $O(\epsilon)$ 的总质量误差，不足以在逼近取等时吸收。

## 4. 闭合顺序

对已限定 $B_*$ 的组分解，应用 (4) 并将斜率放大及 $v_{\rm act}$ 的误差还原。由 (1) 和 $s\le\sigma_K$，
$$
          \mathcal E\ge E-O_{B_*}(\epsilon+k^2)\mathcal L,\qquad
                        \mathcal L\lesssim_{B_*} E .
$$
因此先取 $K-2$ 足够小，再取 $k$ 足够小，便有 $\mathcal L\lesssim_{B_*}\mathcal E$。

为不循环选取常数，先固定 $H>\max(5,1+\sup 1/Z_2)$，对 $1/z_j>H$ 的尾组定义质量 $\tau$（消去初始 $O(k^2)$ 后分组）。当 $\tau<\tau_0$，删尾并归一，余下调用 $B_*=H$，按 L08n §3 的同一 $L_E(N)-L_E(Y)$ 估计，取固定 $\tau_0$ 小到足以吸收。若 $\tau\ge\tau_0$，尾列合成一组，另取 $B_*=\max(H,\sup(1/Z_2)/\tau_0)$。两次用到的 $B_*$ 为绝对常数，取两种正的指数余量中较小者，得某个绝对 $\epsilon_0>0$。这是先控制轻尾再审大尾，没将轻尾阈值取成依赖自身的函数。

据此对 $2\le K\le2+\epsilon_0$ 恢复 (4) 所需全部主式余量（这里指 L08n (4)）。每个固定 $K$ 按 L08n §4 及 L13f 末段恢复真实表，使用真实 $R\succeq0$、$k^{t-2}$ 权、配平余量，以及 L13 (9) 的 $O(k^{1/t})$ 相对误差和 L08g §3 的 $O(k^2)$ 相对迹余差；未改变负槽的包罚极值次序。选择
$\eta=2(3+\epsilon_0)/(4+\epsilon_0)-3/2>0$
即得定理。原表条件的转换只需二阶正矩阵的幂差商及紧性。

**余下义务。** 本稿不提供远离 $K=2$ 时 (4) 的可吸收小常数。更一般的实指数需要能利用分散量的正余量，或直接比较非交换核，而不是把仿射配齐直接外推。

