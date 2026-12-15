# L08l：短行真下界，负梯度可同时出现于两行

**定理。** 固定 $3/2\le p<2,\ q=p/(p-1),\ \alpha=q-2$ 和 $0<\delta\le1$。任取两块行、任意有限列数的相容复矩形块阵 $T$。令
$$
 C=(\|T_{ij}\|_p),\qquad V=J_p(C),\qquad C=J_q(V),
$$
$J_p$ 将奇异值换为 $p-1$ 次幂，零不变。交换行并按齐次性归一，设
$$
 V=\binom{a^\top}{m b^\top},\quad a,b\in\mathbb R^n,\quad
 \|a\|_2=\|b\|_2=1,\quad0<m\le1,\quad h=a^\top b>0,\qquad
 (VV^\top)^{\alpha/2}=\begin{pmatrix}A&k\\k&D\end{pmatrix}.
$$
定义
$$
 \rho_i=a_i b_i/h,\quad n_-=\sum_{b_i<0}|\rho_i|,\quad
 \mu_i=\begin{cases}-A a_i/(k m b_i)&a_i<0,\\0&a_i\ge0.\end{cases}
$$
这里 $C\ge0$ 给出 $a_i<0\Rightarrow b_i>0,\ 0<\mu_i\le1$；相似地 $b_i<0\Rightarrow a_i>0$。存在只依赖 $p,\delta$ 的 $\varepsilon>0$，使
$$
 \boxed{\quad h\le\varepsilon,\qquad
        m^\alpha(1+n_-)^2\le\varepsilon,\qquad
        \sum_i b_i^2(1-\mu_i)^2\ge\delta
 \qquad\Longrightarrow\qquad \|T\|_p\ge\|C\|_p .\quad} \tag{1}
$$
$VV^\top=(CC^\top)^{p-1}$ 确保 $h\ge0$；单行或 $h=0$ 的下界是逐行比较，毋须条件。各标量限制都是对**真梯度表**而言，不是对各块取绝对值后的替代试验。

$1-\mu_i=(C_{1i})/(k m b_i)$ 在负上槽成立。故允许任意多上下负梯度，包含原零块；靠近原零块的上负列甚至可占短行绝大部分质量，但不能耗尽第三项。下负列的总抵消比 $n_-$ 可随 $m\to0$ 无界增长。这与 [L13c](L13c-balanced-all-exponents.md)、[L13d](L13d-signed-zero-neighborhood.md) 所用的正紧行比不同。尚未涵盖任意抵消、第三项趋零或任意行夹角。经典推导，未 Lean，不主张首创。

## 1. 带符号对偶与负槽选择

沿用 [L08k](L08k-dominant-row.md) 的 $s=q/2,\ \beta=\alpha/2,\ F,b_S,k_S,\ell_S,\ell'_S$ 和
$$
 r=\sqrt{1-h^2},\quad \xi=mh,\quad L=k/\xi,\quad g=k\xi,\quad D_*=D-(mr)^\alpha .
$$
下文看 $h\to0,\ m^\alpha(1+n_-)^2\to0$，所有隐常数仅依赖 $p$，另行标出依赖 $\delta$ 或辅助参数者。于是 $r\asymp1$，L08k (4) 仍成立，且 $D\asymp m^\alpha$。记
$$
 \mathcal U=\{i:a_i<0\},\quad \mathcal N=\{i:b_i<0\},\quad
 \mathcal P=\{i:a_i b_i>0\},\quad w=\sum_{\mathcal P}\rho_i=1+n_-+\zeta,
 \quad\zeta=\sum_{\mathcal U}|\rho_i|.
$$
由 $C\ge0$，
$$
 \begin{aligned}
 i\in\mathcal U:\quad& a_i=-\mu_i k m b_i/A,\quad
 |\rho_i|=\mu_i L m^2 b_i^2/A,\quad
 \zeta\lesssim m^2,\quad \sum_{\mathcal U}a_i^2\lesssim \xi^2m^2;\\
 i\in\mathcal N:\quad& |b_i|\le Lh a_i/D,\quad
                         |\rho_i|\lesssim a_i^2/m^\alpha.
 \end{aligned}\tag{2}
$$
故 $m^\alpha w^2\to0$，且 $1\le w,\ hw\le1$。

令 $X_i,Y_i$ 为上下形状，$U_{\rm test}=[a_i X_i;m b_iY_i]$（逐列堆叠）。正梯度槽取对应原块的单位 Schatten $q$ 对偶支撑。负梯度槽可自由选，零梯度槽忽略。只须使
$$
 \Psi=A\sum a_i^2 F(X_i)+Dm^2\sum b_i^2 F(Y_i)
       +g\sum\rho_i[F(X_i)+F(Y_i)]-F(U_{\rm test})\ \ge0. \tag{3}
$$
确实各形状的权恰是 $V_{ji}C_{ji}$，其中 $j$ 表行。按 [L13](L13-signed-near-orthogonal.md) §1 的 Young 配对，
$(q-1)\|T\|_p^p\ge q\operatorname{Re\,tr}U_{\rm test}^* T-F(U_{\rm test})$。
正槽给 $(q-1)V_{ji}C_{ji}$，负槽用 $q(1-x)\ge1-x^q$ 和 Hölder 同样给至少该数，$x$ 是形状的 $q$ 范数。故 (3) 足够。没有在原下界里以普通上界对偶代替带符号测试。

将块补零至同阶。先用各列右酉令 $a_i>0$ 处 $X_i\succeq0$；再用下行左酉使
$$
                  Y_0=w^{-1}\sum_{\mathcal P}\rho_iY_i\succeq0.
$$
在 $\mathcal U$ 另用各自列右酉使 $Y_i\succeq0$，并选 $X_i=Y_i$。在 $\mathcal N$ 选 $Y_i=Y_0$。这些酉变换对原输入与测试同步实施。令
$$
 S=\sum a_i^2 X_i,\qquad
 Y=\sum\rho_iY_i=Y_0+\sum_{\mathcal U}|\rho_i|(Y_0-Y_i).
$$
未用形状可填 $S$。$Y$ 自伴但不假设它半正定。记
$$
 \begin{aligned}
 E_0&=\sum_{i\notin\mathcal U}a_i^2 b_S(X_i),\qquad
 E=\sum_i a_i^2 b_S(X_i),\qquad R_b=\sum b_i^2 k_S(Y_i),\\
 R_X&=\sum_{\mathcal P}\rho_i b_S(X_i),\qquad
 R=b_S(Y_0)+\sum_{\mathcal P}\rho_i b_{Y_0}(Y_i),\qquad R'=R+m^2R_b,\\
 P&=E_0+\xi^2(R_X+R').
 \end{aligned}\tag{4}
$$
下文 $o(P)$ 一致于列数、维数、秩及所有允许的形状和质量，即由上述两个小参数的趋零函数乘 $P$ 控制。由 (2) 和 $\mathcal U$ 上 $Y_i\succeq0$，
$$
 E\lesssim P,\qquad
 b_S(Y)+b_S(Y_0)\lesssim R',\qquad
 b_S(S+Y-Y_0)+b_{Y_0}(Y)\lesssim m^4(R_b+R).
 \tag{5}
$$
后式用 $\sum_{\mathcal U}|\rho_i|\lesssim m^2$，对 $Y-Y_0$ 的 $q$ 次幂和两侧二次权分别用 Jensen，再用 L08k (2)、(3) 或 [L08c](L08c-two-cluster-lift.md) (2) 的准三角。例如 $b_{Y_0}(Y_i)\lesssim b_S(Y_0)+k_S(Y_i)$ 在 $\mathcal U$ 成立。

## 2. 对有符号列复用 Gram 估计

以 $U_{\rm test}$ 代 L08k 的 $T$。仍记 $\mathcal A=[a_i X_i]$、$U_i=X_i-S$、$U=[a_iU_i]$、
$B=[b_iY_i]$、$B_\perp=B-hY a^\top=ZO,\ OO^*=I,\ Oa=0$。
有
$$
 b_{rS}(Z)\lesssim R_b+R,\qquad
 m^\alpha\operatorname{tr}|B_\perp|^\alpha U^*U=o(P). \tag{6}
$$
第一式用 L08k §2 的首段，此处 $r\asymp1$，所以该处可在全部列取 $N_i=(Y_iY_i^*)^{1/2}$。确切地写
$Z^2-r^2 S^2=SH^*+HS+J$，其中
$$
 H=\sum b_i^2(N_i-S)-h^2(Y-S),\qquad
 J=\sum b_i^2(N_i-S)^2-h^2(Y-S)^2.
$$
由 (5) 得 $\ell'_S(H)+\|J\|_s^s\lesssim R_b+R$，其余混合谱估计不变。

第二式用 L08k (7) 的三线证明，仅需替换权。确有
$$
 \sum|a_i b_i|\le2hw,\qquad
 \sum|a_i b_i|F(Y_i-S)\lesssim hwR'
$$
（正列用 $b_S(Y_i)\lesssim b_S(Y_0)+b_{Y_0}(Y_i)$，负列用选择和 (2)）。故实部一端的乘积项至多
$C E^{1/p_*}(h^2 w^2R')^{1/q}$，$p_*=2q/\alpha$；扣除 $h(Y-S)a^\top$ 也有该界。实部零端无改变。于是 (6) 第二式左侧至多
$$
 C m^\alpha E+C (m^\alpha w^2)^{\alpha/q} E^{2/q}(\xi^2R')^{\alpha/q}
        =o(P).
$$
同理
$$
 \xi^2 m^\alpha\big[R'+(R_b+R)^{\alpha/q}(R')^{2/q}\big]=o(P).
$$

因此 L08k (9)–(12) 整段在此仍有效，所用 $R_Y$ 以 $C R'$ 替代。确实两个切平面只需 $Ua=0,\ B_\perp a=0$；$Y_u=S+u(Y-S)$ 是自伴，$\ell_S(Y-S)+F(Y-S)\lesssim R'$。梯度配对的两个相对误差上界分别为
$$
 C\xi m\,m^\alpha\sqrt{(R_b+R)\operatorname{tr}|B_\perp|^\alpha U^*U},
 \qquad C\xi^2 m^{1+\alpha/2}\sqrt{(R_b+R)R'} ,
$$
均为 $o(P)$。没有改变 $D_*$、$g$ 及各一次项的系数。

## 3. 两个 Jensen 差各须保留一部分

令 $S_b=(BB^*)^{1/2}$，
$$
 J_b=\sum b_i^2 k_{S_b}(Y_i),\qquad
 \mathcal J=\sum b_i^2 F(Y_i)-h^2 F(Y)-r^2 F(Z/r).
$$
有
$$
 m^q\big[r^\alpha R_b-k_{rS}(Z)\big]\ \ge\ \xi^2m^2 J_b-o(P). \tag{7}
$$
先如 L08k §5 写成 $m^q r^\alpha(\mathcal J+h^2 k_S(Y))$。仍有
$\mathcal J=\sum b_i^2 G(Y_i)-h^2G(Y)$，$G=k_{Z/r}$。
L08k (14) 之后的逐列估计对 $\theta_i=ha_i/b_i$ 可能为负时，把误差前的 $\theta_i$ 换成 $|\theta_i|$ 即可：当 $\theta<0$，
$$
 G(N)-(2\theta-\theta^2)G(Y)-\theta DG|_Y[N-Y]
 =(1-\theta)G(N)+(\theta^2-\theta)G(Y)
      +\theta[b_Y(N)-s\ell_{Z/r}(N-Y)] .
$$
前两项非负，$b_Y$ 对任意自伴基点按一阶余差定义。$Y$ 不必正，(14) 的证明只需在端点用 $|Y|^\alpha$。因 $\sum\rho_i(Y_i-Y)=0$，
$$
 r^\alpha\mathcal J\ge-C h^2\sum|\rho_i|
                   [b_Y(Y_i)+\ell_Z(Y_i-Y)] .
$$
由 (2)、(4)、(5) 及一阶余差准三角，
$\sum|\rho_i| b_Y(Y_i)\lesssim R'$：其中 $\mathcal N$ 上的和为
$n_- b_Y(Y_0)\lesssim w m^4(R_b+R)\lesssim R'$。用 (3) 型改权（L08k (3)）从 $rY$ 换到 $Z$，由
$F(Z-rY)\lesssim R_b+R$ 和 $\sum|\rho_i|\le2w$，右端负量的绝对值乘 $m^q$ 后至多
$$
 C\xi^2m^\alpha\left[R'+(R_b+R)^{\alpha/q} w^{\alpha/q}(R')^{2/q}\right]=o(P).
$$
这里 $F(Z-rY)\lesssim R_b+R$ 由 (6)、(5) 得到；起点权 $r^\alpha|Y|^\alpha$ 由 $b_Y$ 控制。

另一方面 $\mathcal J\ge J_b-h^2G(Y)$，这是因为
$\sum b_i^2G(Y_i)=J_b+k_{Z/r}(S_b)$；并且 $G(Y)\lesssim R_b+R$ 由 (5)、(6) 和 $r\asymp1$ 成立。取最后一个下界的比例
$\xi^2m^2/(m^q r^\alpha)=o(1)$，其余比例用上一段的 $-o(P)$，得 (7)，因 $h^2\xi^2m^2(R_b+R)=o(P)$。

设 $S_a=(\mathcal A\mathcal A^*)^{1/2}$。对每个固定 $\eta>0$，
$$
 J_X:=\sum a_i^2 k_{S_a}(X_i)
 \ \ge\ c_q E_0+(1-\eta)\sum_{\mathcal U}a_i^2 k_S(X_i)-o_\eta(P).
 \tag{8}
$$
确实 $k_S(S_a)\le\sum a_i^2 k_S(X_i)\le E$。在 $\mathcal U$ 上用 [L10](L10-signed-projection.md) (4) 的 Gram 近三角，
$k_{S_a}(X_i)\ge(1-\eta)k_S(X_i)-C_\eta k_S(S_a)$，而这组的 $a_i^2$ 总量为 $O(\xi^2m^2)$。其余项由 (2) 型比较（L08k (2)）控制
$\sum_{i\notin\mathcal U}a_i^2 b_{S_a}(X_i)$，这至少为
$E_0-b_S(S_{\rm reg})$，其中 $S_{\rm reg}$ 为该组按 $a_i^2$ 归一后的均值。由
$S_{\rm reg}-S=-(\sum_{\mathcal U}a_i^2 U_i)/(\sum_{i\notin\mathcal U}a_i^2)$
和带权 Jensen，
$b_S(S_{\rm reg})\lesssim(\sum_{\mathcal U}a_i^2)E=o(P)$。故得 (8)。

## 4. 负槽的两种抵消

写 $[H,K]=\operatorname{Re\,tr}S^\alpha H K^*$。代入 L08k §6 中短行的精确恒等式和本稿 (7)、(8)，按 L08k (15) 的第一种写法得
$$
 \begin{aligned}
 \Psi&\ge J_X+m^2D_*R_b+\xi^2m^2 J_b+g\mathcal B-o(P),\\
 \mathcal B&=\sum\rho_i[b_S(X_i)+b_S(Y_i)-q[U_i,Y_i-S]]
                                    -s\ell_S(Y-S).
 \end{aligned} \tag{9}
$$
$\mathcal U$ 上 $X_i=Y_i$，故每项括号恰是 $2k_S(Y_i)$。又
$\ell_S(Y-S)=\ell_S(Y_0-S)+O(m R')$ 由 (5)。
$\mathcal N$ 上 $g\sum|\rho_i|b_S(X_i)\lesssim \xi^2 E_0/m^\alpha=o(P)$。
在 $\mathcal P\cup\mathcal N$ 上先扣掉 $Y_0-S$ 的交叉项；其总代价为 $o(P)$，因为
$$
 \ell_S\left(\sum_{\mathcal P\cup\mathcal N}\rho_i U_i\right)
       \le h^{-2}\sum_{i\notin\mathcal U} a_i^2\ell_S(U_i)\lesssim h^{-2}E_0.
$$
这用的是**带符号均值**，不是把负质量加到正质量上。$Y_i$ 的余差满足精确等式
$$
 \sum_{\mathcal P\cup\mathcal N}\rho_i b_S(Y_i)
  =(1+\zeta)b_S(Y_0)+\sum_{\mathcal P}\rho_i b_{Y_0}(Y_i).
$$
因此
$$
 \begin{aligned}
 g\mathcal B\ge{}&
 -2g\sum_{\mathcal U}|\rho_i|k_S(Y_i)+g\,\mathcal B_+-o(P),\\
 \mathcal B_+={}& k_S(Y_0)
   +\sum_{\mathcal P}\rho_i\{b_S(X_i)+b_{Y_0}(Y_i)-q[U_i,Y_i-Y_0]\}.
 \end{aligned}\tag{10}
$$

证明 $g\mathcal B_+\ge c_q\xi^2(R_X+R)-o(P)$。将 $\mathcal P$ 中 $a_i<m h b_i$ 的列划作稀列，余下为常列。稀列的 $\rho$ 总量不超过 $m$。常列满足
$\sum_{\rm 常}\rho_i\ell_S(U_i)\lesssim E_0/(m h^2)$，另有
$$
 \sum_\mathcal P\rho_i\ell_S(Y_i-Y_0)\lesssim w R .
$$
后式由 L08k (2)、(3) 从 $Y_0$ 改到 $S$ 再求和即得。故常列交叉项乘 $g$ 后为 $O(\sqrt{mw}\,P)=o(P)$。

稀列逐项有
$$
 b_S(X_i)+b_{Y_0}(Y_i)-q[U_i,Y_i-Y_0]
 \ge c_q[b_S(X_i)+b_{Y_0}(Y_i)]-C_q b_S(Y_0).
$$
为核对系数，先将 $Y_0$ 换成 $S$，则左端成为
$k_S(X_i)+k_S(Y_i)+s\ell_S(X_i-Y_i)$，由 $X_i\succeq0$ 可控制
$b_S(X_i)+b_S(Y_i)$。换回时交叉项误差由 Cauchy–Schwarz、Young 可任意小倍吸收，代价为 $C b_S(Y_0)$。同样对任意 $\eta'>0$，
$$
 |b_{Y_0}(N)-b_S(N)|\le\eta' b_S(N)+C_{\eta'} b_S(Y_0) .
$$
确实差为 $b_{Y_0}(S)+(DF_S-DF_{Y_0})[N-S]$；对第二项沿 $S$ 至 $Y_0$ 积分 Hessian，依 L08 (7) 和 L08k (3) 及半正定二次型 Cauchy–Schwarz，其绝对值至多
$C\sqrt{b_S(Y_0)(b_S(N)+b_S(Y_0))}$。取 $\eta'$ 足够小再用余差准三角即可。稀列误差按 $\rho$ 求和后被 $k_S(Y_0)\gtrsim b_S(Y_0)$ 吸收。至此 (10) 的正部分已证。

## 5. 负上槽的精确平方与短行换锚

将 (8) 代入 (9)，合并 (10)。在 $\mathcal U$ 的 $k_S(Y_i)$ 前面的三个系数必须一起算：
$$
 (1-\eta)a_i^2-2g|\rho_i|+m^2D_* b_i^2
 =\xi^2m^2 b_i^2\left[(1-\mu_i)^2-\eta\mu_i^2+O(m^\alpha)\right],
$$
由 (2) 和 L08k (4) 得到。其余列同式只取 $m^2D_* b_i^2$，因为 $\mu_i=0$。故
$$
 \Psi\ge c_q[E_0+\xi^2(R_X+R)]
          +\xi^2m^2\left[J_b+\sum b_i^2(1-\mu_i)^2 k_S(Y_i)-\eta R_b\right]
          -o_\eta(P).
$$
令 $d_i=b_i^2(1-\mu_i)^2\le b_i^2$。短行左 Gram 的一阶余差分解给
$R_b=J_b+k_S(S_b)$。由 L10 (3) 的双谱基比较和 Hilbert–Schmidt 三角，
$$
 k_S(S_b)\lesssim k_S(Y_i)+k_{S_b}(Y_i).
$$
乘 $d_i$ 求和，用 $\sum d_i\ge\delta$ 即得
$R_b\lesssim_\delta J_b+\sum d_i k_S(Y_i)$。先按 $\delta,p$ 固定充分小的 $\eta$，再缩小 (1) 前两项的上限，便有 $\Psi\gtrsim_{\delta,p} P$。由 (3) 得证。

**参数检验。** 这允许两行均有负梯度且下负质量趋于无穷。例如令 $m\downarrow0$，$d=m^{\alpha/4}$，$h_0=m^{2\alpha}$，
先取
$$
 \bar a=(1,1,m^2 h_0/4,-m^2 h_0/4),\qquad
 \bar b=(h_0/d+h_0,-h_0/d,1,1)
$$
再各自归一成 $a,b$。有 $h=h_0/(\|\bar a\|_2\|\bar b\|_2)$、$n_-=1/d$。第二列下负的 $D|b_2|/(L h a_2)=O(m^\alpha/d)=o(1)$；第四列上负的 $\mu_4\to1/2$，故 $C=J_q(V)$ 逐项非负，且 (1) 的第三项离零。原表可由非负标量块实现，此例仅检查窗口的量词；定理的形状和尺寸不受它限制。未解决 $m^\alpha n_-^2$ 不小或第三项退化的情形。

