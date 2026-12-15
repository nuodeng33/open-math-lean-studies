# L08m：右谱截断与全部次临界下负抵消

沿用 [L08l](L08l-short-row-signed.md) 的原下界、真梯度表及所有标量记号。**定理。** 固定 $3/2\le p<2$，令 $q=p/(p-1),\ \alpha=q-2$。每个固定 $0<\delta\le1$ 均有只依赖 $p,\delta$ 的 $\varepsilon>0$，使任意相容有限复矩形两块行、多块列的 $T$ 满足
$$
 \boxed{
 h\le\varepsilon,\qquad m^\alpha(1+n_-)\le\varepsilon,\qquad
 \sum_i b_i^2(1-\mu_i)^2\ge\delta
 \quad\Longrightarrow\quad \|T\|_p\ge\|C_p(T)\|_p .}\tag{1}
$$
与 L08l 的区别是下负抵消比 $1+n_-$ 不再平方。由 $C=J_q(V)\ge0$ 总有 $n_-\le L/D=O(m^{-\alpha})$（$h$ 小时），故 (1) 包含 $n_-=o(m^{-\alpha})$ 的**全部**增长阶，甚至包含临界阶前系数充分小的情形。比如 L08l 末例可把 $d$ 改为 $m^{3\alpha/4}$，此时 $m^\alpha n_-\to0$ 而 $m^\alpha n_-^2\to\infty$。不覆盖一般临界系数、第三条件退化或一般角度。经典证明，未 Lean，不作首创声明。

只需排除满足 $h\to0,\ m^\alpha(1+n_-)\to0$ 及第三条件的违例序列。若 $n_-$ 有界，已由 L08l 排除；故可取子列设 $n:=n_-\to\infty$。本稿 $n$ 只表示这个实质量，不表示列数。记 $w=1+n+\zeta\asymp n$，于是 $h w\le1,\ m^\alpha w\to0$。下文严格保留短行 Jensen 差；先对下负槽作**右侧**截断，所得带符号均值不再自伴。若把左、右二次权混用，或者丢掉短行中与 $D$ 有关的正项，均不能得到这里的量词。

## 1. 修正测试及账本

沿用 L08l §1 各列的酉规范与正槽测试，$\mathcal U$ 上仍选 $X_i=Y_i\succeq0$。记
$$
 S=\sum a_i^2 X_i,\qquad Y_0=w^{-1}\sum_\mathcal P\rho_iY_i\succeq0 .
$$
取固定大常数 $K$，设
$$
 d^\alpha=K w,\quad
 \Pi=1_{(0,\infty)}(Y_0^2-d^2 S^2),\quad
 G_+=(Y_0^2-d^2 S^2)_+,\quad
 H=Y_0\Pi,\quad B_0=\operatorname{tr}\Pi Y_0^q .
$$
在 $\mathcal N$ 上改选 $Y_i=Y_0-H$。与 L08l 中一样，仅需证明该测试的带符号迹差 $\Psi$（该文 (3)）非负。带符号均值为
$$
 Y=\sum\rho_iY_i=Y_0+nH+W,\qquad
 W=\sum_{\mathcal U}|\rho_i|(Y_0-Y_i).
$$
沿用 [L08k](L08k-dominant-row.md) 的 $F,b_S,k_S,\ell_S,\ell'_S$。由 [L10](L10-signed-projection.md) (6)、(11) 及压缩 Jensen（此处投影作用于右侧），
$$
 \begin{aligned}
 &F(Y_0)-F(Y_0-H)\ge B_0,\qquad
   \operatorname{tr}\Pi S^q\le d^{-q}B_0,\qquad
   \operatorname{tr}G_+^s\le B_0,\qquad F(H)\le B_0,\\
 &\ell'_S(H)\le d^{-\alpha}B_0,\qquad
 0\le\operatorname{Re\,tr}S^\alpha Y_0^2\Pi\le 2d^{-\alpha}B_0 .
 \end{aligned}\tag{2}
$$
例如 $\ell'_S(H)=\operatorname{tr}\Pi S^\alpha\Pi Y_0^2$；末式写 $Y_0^2\Pi=G_++d^2S^2\Pi$ 即得。另有
$$
 \ell_{Y_0}(H)=B_0,\quad \ell'_{Y_0}(H)\le B_0,\quad
 B_0+\ell_S(H)\lesssim b_S(Y_0).
 \tag{3}
$$
第二式由 $\Pi Y_0^\alpha\Pi\preceq(\Pi Y_0^2\Pi)^{\alpha/2}$；第三式先用
$B_0\le2\operatorname{tr}\Pi S^q+2\|Y_0^{q/2}-S^{q/2}\|_2^2$ 和 L10 (3)，再由 L08k (3) 从 $Y_0$ 改权至 $S$。不需要 $\ell_S(H)$ 同样具有 $d^{-\alpha}$ 小因子。

保留 L08l (4) 定义的 $E_0,E,R_X,R_b$（用新测试），另设
$$
 \begin{aligned}
 R_D&=\sum_\mathcal P \rho_i b_{Y_0}(Y_i),\qquad R=b_S(Y_0)+R_D,\qquad
 M=R+m^2R_b+nB_0,\\
 P&=E_0+\xi^2(R_X+M),\\
 B&=[b_i Y_i],\quad U_i=X_i-S,\quad U=[a_iU_i],\qquad
 B_\perp=B-hYa^\top=ZO,\quad OO^*=I,\quad Oa=0,\\
 C_*&=Z/r,\qquad G(N)=k_{C_*}(N),\quad
 J_C=\sum b_i^2 G(Y_i),\qquad \mathfrak P=P+m^q J_C .
 \end{aligned}\tag{4}
$$
这里 $C_*$ 不是原压缩表；$r\asymp1$。$o(\mathfrak P)$ 等记号对全维数、列数和秩一致。由 L08l (2)、(5) 的证明和 (2)–(3)，
$$
 \begin{gathered}
 E\lesssim P,\qquad
 F(W)+\ell_S(W)+\ell'_S(W)+\ell_{Y_0}(W)+\ell'_{Y_0}(W)
       \lesssim m^4(R_b+R),\\
 F(W)\lesssim m^{2q}(R_b+R),\qquad
 \ell'_S(Y-S)\lesssim M,\quad F(Y-S)\lesssim M+n^q B_0.
 \end{gathered}\tag{5}
$$
注意 $W$ 的两估计分别用于二次权和 $q$ 次量，不用 $F(Y-S)\lesssim M$。

## 2. 正交形状的修正估计

仍有
$$
 b_{rS}(Z)\lesssim R_b+R,\qquad
 m^\alpha\operatorname{tr}|B_\perp|^\alpha U^*U=o(P).
 \tag{6}
$$
首式用 L08l §2 的 $N_i=(Y_iY_i^*)^{1/2}$ 展开。此处将其 $J$ 中 $(Y-S)^2$ 换成 $(Y-S)(Y-S)^*$。所需
$h^2\ell'_S(Y-S)+h^q F(Y-S)\lesssim R_b+R$ 由 (2)–(5) 和 $hn\le1$ 成立。

第二式通过在 L08k (7) 的三线法中先分离共同形状得到。令
$$
 V'=[b_i(Y_i-Y_0)],\qquad V'_\perp=V'-h(Y-Y_0)a^\top .
$$
有
$$
 B_\perp=Y_0(b-ha)^\top+V'_\perp,\qquad
 B_\perp^*B_\perp\preceq2\mathcal L^*\mathcal L,\qquad
 \mathcal L=\operatorname{col}\big(I\otimes d S,\ G_+^{1/2}(b-ha)^\top,\ V'_\perp\big).
$$
这用 $Y_0^2\preceq d^2 S^2+G_+$ 和 $\|b-ha\|_2\le1$，没有将非交换正和的幂作逐项算子上界。用 L08k §2 同一 $A_i=(S^2+U_i^*U_i)^{1/2}$、$U(z)=[a_iU_i A_i^{\beta-z}]$ 和
$\mathcal F(z)=U(z)\mathcal L^*(\mathcal L\mathcal L^*)^{(z-1)/2}$。
实部零端仍由 $C E^{1/2}$ 控制；实部一端首组只给 $C d E^{1/2}$。其余两组共给
$$
 C E^{1/p_*}(h^2 w M)^{1/q},\qquad p_*=2q/\alpha .
$$
详言之，对系数向量 $v$ 满足 $\|v\|_2\lesssim1,\ \sum|a_i v_i|\lesssim hw$，块形状 $N_i$ 满足 $\sum|a_i v_i|F(N_i)\lesssim h M$，L08k 的序列 Hölder 直接给
$$
 \sum |a_i v_i|\|U_iA_i^{\beta-1-i\tau}\|_{p_*}\|N_i\|_q
    \lesssim E^{1/p_*}(h M)^{1/q}(hw)^{1/q}.
$$
对 $v=b-ha,\ N_i=G_+^{1/2}$ 用 (2) 和 $w\asymp n$。对 $v=b,\ N_i=Y_i-Y_0$，正列用 $R_D$，下负列用 $nB_0$，上负列用 $m^2(R_b+R)$。扣去 $h(Y-Y_0)a^\top$ 则用
$h^q F(Y-Y_0)\lesssim h^2 w M$，由 $hn\le1$ 及 (5)。三线后乘 $m^\alpha$ 得
$$
 m^\alpha\operatorname{tr}|B_\perp|^\alpha U^*U
 \lesssim K m^\alpha w E+(m^\alpha w)^{\alpha/q} E^{2/q}(\xi^2M)^{\alpha/q}=o(P).
$$

为处理左权，还需如下正量：
$$
 h^2w^2 G(Y_0)\lesssim J_C+h^2 w R_D,\qquad
 m^q h^2 G(Y_0)=o(\mathfrak P). \tag{7}
$$
由 L10 (3) 的 Hilbert–Schmidt 三角，
$G(Y_0)\lesssim G(Y_i)+k_{Y_0}(Y_i)\le G(Y_i)+b_{Y_0}(Y_i)$。取平方根，乘 $a_i b_i$ 在 $\mathcal P$ 求和，第一项用 $\sum a_i^2\le1$，第二项用 $\sum_\mathcal P a_i b_i=hw$，即得首式。第二式用 $w\to\infty,\ m^\alpha w\to0$。

## 3. 非自伴均值下的梯度与二阶项

使用 L08k (9)–(12) 的 $T_u,Y_u=S+u(Y-S),H_1,K_1$；不要求 $Y_u$ 自伴。两个 Gram 切平面和 (9) 不变，(11) 的梯度公式仍成立，误差为 $o(P)$。确实 (12) 只在 $Y_u=S$ 的端点计算；第二个配对含 $(Y-S)S(I-L_\lambda)$，故所需权是 $\ell'_S(Y-S)$。两个误差据 (5)–(6) 至多
$$
 C\xi m^{1+\alpha}\sqrt{(R_b+R)\operatorname{tr}|B_\perp|^\alpha U^*U},
 \qquad C\xi^2 m^{1+\alpha/2}\sqrt{(R_b+R)M},
$$
均为 $o(P)$，用 $\xi^2m^2(R_b+R)\lesssim P$。

L08k (10) 现在改为
$$
 F(U_{\rm test})\le F(T_0)+F(\mathcal A)-F(S)+DF_{T_0}[H_1+K_1]
                      +s\xi^2\ell'_S(Y-S)+o(\mathfrak P). \tag{8}
$$
右 Gram Hessian 第一部分的 $K_1$ 项用
$$
 S^\alpha\preceq a^\top(T_u^*T_u)^\beta a
 \preceq(S^2+\xi^2 Y_u^*Y_u)^\beta .
$$
依 L08k (3) 证明的幂差估计和 $Y_u^*Y_u\preceq2S^2+2(Y-S)^*(Y-S)$，
其替换误差至多
$C\xi^2[\xi^2\ell'_S(Y-S)+\xi^\alpha F(Y-S)]=o(P)$，因为
$\xi^\alpha n^q B_0\le m^\alpha n\,(n B_0)$。第一部分混合项仍为零。

对正的第二部分，$H_1$ 处仍由 $O(E)$ 控制，只须证
$$
 \xi^2m^\alpha\operatorname{tr}(h^2Y_uY_u^*+Z^2)^\beta (Y-S)(Y-S)^*
          =o(\mathfrak P) \qquad (0\le u\le1).
 \tag{9}
$$
将 $Y-S$ 分为 $D_0=Y_0-S+W$ 和 $nH$。前者由 (3)–(6)，在 $[hS,rS]$ 处改权，左端至多
$$
 C\xi^2m^\alpha[M+(R_b+R)^{\alpha/q}M^{2/q}]=o(P)
$$
（用 $h^qF(Y-S)\lesssim R_b+R$）。后者改在 $[hY_0,rY_0]$ 处比较；由 $F(Z-rY_0)\lesssim G(Y_0)$ 及 (3)、(5)，除去 $\xi^2m^\alpha n^2$ 后至多
$$
 C\left[B_0+G(Y_0)^{\alpha/q}B_0^{2/q}
         + h^\alpha M^{\alpha/q}B_0^{2/q}\right].
$$
这里 $h^q F(Y_u-Y_0)\lesssim h^q M+(hn)^q B_0$。首项还原后为 $o(P)$，第二项由 (7) 首式给
$\xi^2m^\alpha n^2 G(Y_0)\lesssim\mathfrak P$，再与首项作幂插值得 $o(\mathfrak P)$。第三项用
$m^\alpha n^{2-2/q} h^\alpha\le m^\alpha n$，因 $hn\le1$ 且 $2-2/q-\alpha\le1$。故 (9) 成立；二次型 Cauchy–Schwarz 也控制混合项，得 (8)。

## 4. 短行恒等式须先合并再估

L08k §6 短行精确恒等式中 $Y^2$ 改为 $YY^*$。消掉 $D$ 的一次项后，**不能**先丢掉 $sD\xi^2\ell_S(Y-S)$。事实上
$$
 \begin{aligned}
 &m^q[r^\alpha R_b-k_{rS}(Z)]+sD\xi^2\ell_S(Y-S)\\
 &=m^q r^\alpha\{J_C+h^2[b_S(Y)-G(Y)]\}
                   +sD_*\xi^2\ell_S(Y-S)\\
 &\ge m^q r^\alpha J_C-o(\mathfrak P).
 \end{aligned}\tag{10}
$$
等式由 $BB^*=Z^2+h^2YY^*$ 直接展开。为证下界，对 $\Delta=Y-Y_0=nH+W$，有
$$
 b_S(Y)-G(Y)
 =b_S(Y_0)-G(Y_0)
 +q\operatorname{Re\,tr}(C_*^\alpha Y_0-S^{q-1})^*\Delta
 +s\ell_{C_*}(\Delta).
$$
首差的负部已由 (7) 控制。$H$ 项有
$\operatorname{Re\,tr}(C_*^\alpha Y_0)^*H=\ell_{C_*}(H)\ge0$，又
$$
 |\operatorname{tr}S^{q-1}Y_0\Pi|
 \le (\operatorname{tr}\Pi S^q)^{1/2}\ell_S(H)^{1/2}
 \lesssim d^{-q/2}\sqrt{B_0 R}.
$$
乘 $m^q h^2 n$ 后为 $o(P)$。对 $W$ 项，利用
$q(C_*^\alpha Y_0-S^{q-1})$ 正是 $b_S-G$ 在 $Y_0$ 处的梯度。$b_S$ 部分按 L08l §4 的 Hessian 积分，$G$ 部分按 L08k (14) 证明中的梯度估计，两者之和的绝对值不超过
$$
 C\sqrt{R+G(Y_0)}
       \sqrt{F(W)+\ell_S(W)+\ell_{Y_0}(W)+\ell_{C_*}(W)}.
$$
这里 $W=W^*$，且 $G(Y_0)\lesssim R_b+R$ 由 (6)；(5) 和 L08k (3) 给
$\ell_{C_*}(W)\lesssim m^4(R_b+R)$。因此该项为 $O(m^2(R_b+R))$，乘 $m^q h^2$ 后是 $o(P)$，证明 (10)。这个步骤精确抵消了 $F(Y)$；孤立估计 $h^2F(Y)$ 会多损失 $n^\alpha$。

## 5. 投影收益与正列账本

令 $[D_1,D_2]=\operatorname{Re\,tr}S^\alpha D_1D_2^*$。代入 (8)、(10) 及两个梯度公式，如 L08l (9) 得
$$
 \begin{aligned}
 \Psi&\ge J_X+m^2D_* R_b+m^q r^\alpha J_C+g\mathcal B-o(\mathfrak P),\\
 \mathcal B&=\sum_i\rho_i\{b_S(X_i)+b_S(Y_i)-q[U_i,Y_i-S]\}
                  -s\ell'_S(Y-S).
 \end{aligned}\tag{11}
$$
此处已用 (5) 将 $\xi^2$ 换成 $g$。把 $\mathcal N$ 的 $Y_i$ 暂时换回 $Y_0$，所得式记 $\mathcal B_{\rm old}$，同时均值换回 $Y_{\rm old}=Y_0+W$。则
$$
 g(\mathcal B-\mathcal B_{\rm old})\ \ge\ \tfrac12 g n B_0-o(P).\tag{12}
$$
确切地，差的主项除以 $n$ 为
$$
 F(Y_0)-F(Y_0-H)-q\operatorname{Re\,tr}S^\alpha Y_0^2\Pi
                                -s n\ell'_S(H).
$$
这是把 $b_S$ 的线性项和右权 $\ell'_S$ 在 $Y_0-S$ 的一次项合并所得，使用 $Y_0,S$ 自伴而非二者可交换。由 (2) 取 $K$ 足够大后至少为 $B_0/2$。另有涉及 $W$ 的右权配对，其总代价乘 $g$ 后不超过
$C g\sqrt{\ell'_S(W)n^2\ell'_S(H)}=o(P)$，由 (2)、(5)。余下上槽 $U_i$ 的配对总代价乘 $g$ 后不超过
$$
 C g\left(\sum_\mathcal N |\rho_i|\ell_S(U_i)\right)^{1/2}
            \sqrt{n\ell_S(H)}
 \ \lesssim\ \xi^2\sqrt{m^{-\alpha}E_0 n R}=o(P),
$$
由 L08l (2)、本稿 (3) 及 $\xi^2m^{-\alpha}n\to0$。这证明 (12)。

现在 $\mathcal B_{\rm old}$ 可直接复用 L08l §4 的正列、负列抵消。说明其中只需较弱假设的地方：均值偏置 $W$ 由 (5)；下负列上槽用 $|\rho_i|\lesssim a_i^2/m^\alpha$；常列交叉项只需 $\sqrt{mw}\to0$，由 $\alpha\le1$ 和 $m^\alpha w\to0$ 成立；稀列 $\rho$ 质量至多 $m$。故
$$
 g\mathcal B_{\rm old}
 \ge c_q \xi^2(R_X+R)-2g\sum_{\mathcal U}|\rho_i| k_S(Y_i)-o(P).
$$
这里 $R_b$ 仍取**新测试**的定义，因 $W$ 的估计只使用 $\mathcal U$ 部分。

最后 L08l (8) 的主行 Jensen 下界不受下负槽更改影响。由 (11)–(12) 同该文 §5 合并上负槽的三个系数，对任意固定 $\eta>0$ 得
$$
 \Psi\ge c_q\{E_0+\xi^2(R_X+R+nB_0)+m^q J_C\}
     +\xi^2m^2\left[\sum_i b_i^2(1-\mu_i)^2k_S(Y_i)-\eta R_b\right]
     -o_\eta(\mathfrak P).
$$
因为 $J_C\ge J_b=\sum b_i^2 k_{(BB^*)^{1/2}}(Y_i)$ 及 $\xi^2m^2=o(m^q)$，L08l 最后一段的换锚论证以 (1) 第三条件给
$R_b\lesssim_\delta J_C+\sum b_i^2(1-\mu_i)^2k_S(Y_i)$。先取 $\eta$ 充分小，得到 $\Psi\gtrsim_{q,\delta}\mathfrak P$。由 L08l 的带符号 Young 配对即得 (1)，包括原零块、秩亏及任意列数。
