# L08n：二阶参数的共同负试探与正斜率分解

**定理。** 在 [L13f](L13f-net-negative-shorter-row.md)、[L13g](L13g-transposed-saddle-harmonic.md) 的近正交问题中取 $K=2$，即 $p=3/2,\ q=t=3$。对任意固定 $0<\delta\le1$，存在 $\epsilon_\delta>0$，使真梯度 $V=J_p(C_{\rm orig})$ 两行非零、欧氏长度比在 $[\delta,\delta^{-1}]$、行余弦不超过 $\epsilon_\delta$ 时，任意有限复矩形两行块阵均满足
$$
                  \|T\|_p\ge\|C_{\rm orig}\|_p.
$$
这里 $C_{\rm orig}$ 是逐块 Schatten $p$ 范数表。本条**允许任意列数、任意真负槽和正斜率分散**，不借助两列归约。由 $VV^\top=(C_{\rm orig}C_{\rm orig}^\top)^{p-1}$，把两条标量假设改施于 $C_{\rm orig}$ 也成立，容许改小余弦阈值。经典证明，未 Lean；不为端点命题主张首创。本稿着重给出共同负试探和可移植的主式余量；不声称下述核的精确仿射性延续到 $K>2$。

## 1. 一条带下截断的分配引理

设 $a>0,\ 0<\sigma<1$ 在任意固定紧子集内。记
$$
 R=1/a,\quad n=\frac{\sigma a^2}{1+a},\quad p_0=1+n,\quad
 V_0=\frac1{a(1+a)p_0}=\frac{R^3}{R^2+R+\sigma}.
$$
若 $\pi_i>0,\ \sum_i\pi_i=1,\ 0\le v_i\le B,\ \sum_i\pi_i v_i\le V_0$，则可同时选 $0<s\le\sigma$、$a_i>0$，使
$$
 \begin{gathered}
 n_i=\frac{s a_i^2}{1+a_i},\quad p_i=1+n_i,\quad
 w_i=\frac{\pi_i p_0}{p_i},\quad Z_i=a_i(1+a_i)p_i,\qquad v_i\le1/Z_i,\\
 \sum w_i=1,\qquad \sum w_i n_i=n,\qquad
 \sum w_i\frac{a_i}{1+a_i}=\frac a{1+a}.
 \end{gathered}\tag{1}
$$
所有 $a_i,s$ 分别在 $(0,\infty),(0,1)$ 的固定紧子集内，只依赖于 $B$ 和初始紧集，$w_i\asymp\pi_i$。

**证明。** 对 $r>0$ 定义
$$
 u_s(r)=\frac{s}{r^2+r+s},\quad f_s(r)=\frac{r}{r^2+r+s},\quad
 H_s(r)=\frac{r^3}{r^2+r+s}.
$$
记 $u=u_\sigma(R),\ f=f_\sigma(R)$。取 $r_i=1/a_i$，则 (1) 正好要求
$$
 H_s(r_i)\ge v_i,\qquad \sum\pi_i u_s(r_i)=u,\qquad
                             \sum\pi_i f_s(r_i)=f.
 \tag{2}
$$
确实 $u_s=n_i/p_i$、$f_s=a_i/[(1+a_i)p_i]$，第二个质量等式也由前一个和 $w_i p_i=\pi_i p_0$ 推出。

$H_s$ 严格递增满射正半轴，反函数 $\psi_s$ 在零延拓为零。$u_s\circ\psi_s$ 严格递减、严格凸，因为导数
$$
             -\frac{s(2r+1)}{r^2(r^2+2r+3s)}
$$
严格递增。取 $0<d\le R/2$ 足够小，使 $u_\sigma(d)$ 仍大于 $u_\sigma\circ\psi_\sigma$ 在 $V_0$ 处的切线在 $0$ 处的值。严格凸性、零端值 $1$ 和紧性保证可以统一取 $d$。令
$$
 r_i^*(s)=\max(d,\psi_s(v_i)),\qquad m(s)=\sum\pi_i u_s(r_i^*(s)).
$$
截断后各值仍在上述切线之上，故 $m(\sigma)\ge u$。$m$ 连续递增：未截断时固定 $v_i>0$ 有
$\partial_s r=r/(r^2+2r+3s)$，代入 $u_s$ 即得严格递增，截断支亦然。又 $m(s)\le s/(d^2+d)$，故有 $s_0\in(0,\sigma]$ 使 $m(s_0)=u$，且 $s_0$ 一致离零。

对 $s_0\le s\le\sigma$，令 $u_s(r_i)=(u/m(s))u_s(r_i^*(s))$。则 $r_i\ge r_i^*(s)$ 随 $s$ 连续，且一致有界：$v_i\le B$ 使 $r_i^*$ 一致有界，缩放系数至少为 $u$。置概率 $\gamma_i=\pi_i u_s(r_i)/u$，用 $\mathbb E$ 表示对应平均，$\rho=s/\sigma$。由 $\sum\pi_i=1$，
$$
 \mathbb E(r^2+r)=\rho R(R+1),\qquad
              \sum\pi_i f_s(r_i)-f=\frac u{s}(\mathbb E r-\rho R).
$$
在 $s=\sigma$ 由 Jensen 得 $\mathbb E r\le R$。在 $s=s_0$ 没有缩放，故
$$
 \mathbb E r^3=\frac{s}{u}\sum\pi_i H_s(r_i)
              \le\rho R^3+\mathbb E[\mathbf1_{r=d}d^3].
$$
因此
$$
 (R^2+2R)(\mathbb E r-\rho R)
 =\mathbb E[r(r-R)^2]-\mathbb E r^3+\rho R^3
 \ge\mathbb E[r(r-R)^2-\mathbf1_{r=d}d^3]\ge0
$$
（末步只需 $d\le R/2$）。介值即得 (2)。这也处理了极大正斜率的极限 $v_i=0$。证毕。

## 2. 主式、虚拟分组与负试探

沿用 L13f §1 的配平、包罚和取极值顺序。$h>0$；两组净质量非负用 [L13](L13-signed-near-orthogonal.md)。交换两行后，$G$ 组净负 $-n$，$E$ 组剩正质量 $p_0\pi_j$。余下只须 $\sigma=n(1+a)/a^2$ 离 $0,1$：否则由 L13f (2) 及 [L13d](L13d-signed-zero-neighborhood.md) 的小缺口情形处理。$a=A/B$ 在正紧集，允许任一侧。为免混淆，第一节的 $B$ 只作谐变量上界，今后用 $B_*$ 记之。

以下按 L13f (3)，$P,Q\succeq0,\ X=P^{K/2},Y=Q^{K/2}, C$ 为交叉测试块，$N_j$ 为保留正弱槽；$D^*$ 是全部保留负槽使用的同一试探。记
$$
 \begin{aligned}
 \ell_a(x,y)&=y^{K-1}G_K(ax/y)/G_K(a),&
 \omega_a&=a G_K'(a)/G_K(a),\\
 J_a&=\sum_{x,y}\ell_a(x,y)|C_{xy}|^2
      -[\omega_a F(X)+(K-1-\omega_a)F(Y)]/t,\\
 \mathcal E&=J_a+p_0\sum_j\pi_j[z_j K_X(N_j)+L_E(N_j)]
                        +v_{\rm act}K_Y(D^*)-n L_G(D^*).
 \end{aligned}\tag{3}
$$
双谱基 $x,y$ 分别属于 $P,Q$，零端连续。$F,b,K_X,L_E,L_G$ 全取 L13f 的定义。先设
$\sum\pi_j/z_j\le V_0$ 且 $v_{\rm act}\ge n\sigma$。
用以下统一记号
$$
 \begin{aligned}
 \|L\|_*^2&=\sum_{x,y}(x+y)^{K-1}|L_{xy}|^2,\\
 \mathcal D&=\|P^{t/2}-Q^{t/2}\|_2^2+\|C-P\|_*^2+\|C-Q\|_*^2,\\
 \mathcal L&=\mathcal D+b_X(D^*)+K_Y(D^*)
              +\sum\pi_j[z_j K_X(N_j)+b_Y(N_j)] .
 \end{aligned}\tag{4}
$$
目标为选择 $D$ 并在某个同步酉规范下证明 $\mathcal L\lesssim\mathcal E$。式 (4) 的星权与 L13f 的 $\ell_a$ 权等价。

先允许把正列分成若干组 $i$，总概率 $\pi_i$（以 $i$ 为指标总指组，$j$ 指列），条件概率记 $\pi_{j|i}$。每组或为单列，或满足
$$
 v_i=\sum_{j\in i}\pi_{j|i}/z_j\ge4 ;
$$
对单列也以同式定义 $v_i$。本节暂设 $v_i\le B_*$。用 (1)，第一步最重要的是选取**所有组相同的** $s$。设
$$
 \mathcal E_i=J_{a_i}+p_i\sum_{j\in i}\pi_{j|i}
       [z_j K_X(N_j)+L_E(N_j)]+s n_i K_Y(D^*)-n_i L_G(D^*).
$$
各组关于 $D$ 的可变部分除以 $n_i$ 均为
$$
         2\operatorname{Re\,tr}D^*XC-s\operatorname{tr}D Q D^*
                                   -(1-s)c_0 F(D).
$$
这在全体复矩阵上严格凹且强制，故有同一个极大点 $D$，即 L13f (4) 的解。**没有**把和的极大换成各项极大的和；此处两者相等是因同一极大点存在。

对每组调用纯主式结论：$a_i\ge1$ 时用 L13f (7)–(12)、(14)；$a_i<1$ 时用 L13g (8)–(9)，单列因 $z_j\ge Z_i$，多列因 $1/Z_i\ge v_i\ge4>K-1$。这些证明在进入真实 $R\succeq0$ 和主槽余差之前只需要 $a_i,s$ 在所述紧集、$n_i=s a_i^K/G_K(a_i)$ 与谐预算；不要求虚拟参数来自真实表。特别 L13f 的 (13) 在此不使用。故各组非负，并分别在某个酉规范下有
$$
 \mathcal D_i+b_{X_i}((U_i D)^*)+K_Y((U_i D)^*)
 +\sum_{j\in i}\pi_{j|i}\big[z_j K_{X_i}(U_i N_j)+b_Y(U_i N_j)\big]
 \lesssim\mathcal E_i ,
 \tag{5}
$$
其中 $P_i=U_i P U_i^*, X_i=U_i X U_i^*, C_i=U_i C$，$\mathcal D_i$ 同样变换；常数独立于组数。对帽号推导也可把酉取在左行：若本来作用于下行，再对全部矩阵作同一酉共轭，使下行恢复原基即可。$K_{X_i}(U_iN_j)=K_X(N_j)$，$K_Y((U_iD)^*)=K_Y(D^*)$；$b$ 的规范则须实际对齐。

## 3. 同步规范、核配齐和谐尾

令 $E=\sum_i w_i\mathcal E_i$。选一组 $\mathcal E_{i_0}\le E$ 作全局规范，用 $U_0=U_{i_0}$。对 $W_i=U_0 U_i^*$，由 (5)
$$
 \|(W_i-I)Q^{t/2}\|_2^2
 \le 2\|(C_{i_0}-Q)Q^{(t-2)/2}\|_2^2
       +2\|(C_i-Q)Q^{(t-2)/2}\|_2^2
 \lesssim E+\mathcal E_i .
$$
这是 $W_i C_i=C_{i_0}$，不假设各酉相同。由
$c_0 b_Y(W_iY)=\|(W_i-I)Q^{t/2}\|_2^2$
及 [L08c](L08c-two-cluster-lift.md) (2) 的余差准三角，
$$
 b_Y(U_0N_j)\lesssim b_Y(U_iN_j)+E+\mathcal E_i.
$$
$\mathcal D$ 和 $D$ 用 $i_0$ 组即可。按 $w_i\asymp\pi_i$ 求和得 $\mathcal L\lesssim E$。

$K=2$ 时
$$
     \ell_a(x,y)=(1-\omega_a)y+\omega_a x,\qquad
     \omega_a=a/(1+a).
$$
故 (1) 精确给出 $\sum w_i J_{a_i}=J_a$；不是以 $\sum w_i a_i=a$ 替代。由 $w_i p_i=\pi_i p_0,\ \sum w_i n_i=n$，
$$
                    \mathcal E=E+(v_{\rm act}-ns)K_Y(D^*)\ge E.
 \tag{6}
$$

现在去掉 $B_*$ 限制。取 $H>\max(4,\sup V_0+1)$。若尾组 $\{1/z_j>H\}$ 的质量 $\tau$ 至少为固定小数 $\tau_0>0$，则合为一组，其 $v_i$ 在 $[4,\sup V_0/\tau_0]$；其余为单列。若 $\tau<\tau_0$，将尾组暂删，剩余归一成概率，均值仍不超过 $V_0$。此时用的是 $B_*=H$，常数**与 $\tau_0$ 无关**。按以上取 $D$ 和规范，记对应主式与余差为 $\mathcal E_c,\mathcal L_c$。由
$$
 L_E(N)-L_E(Y)=c_0 b_Y(N)
                    -2\operatorname{Re\,tr}(C-Q)^*(N-Y)Y
$$
和 $Y=Q^{(t-2)/2}Q^{1/2}$，后一配对模由
$C\sqrt{\mathcal D\,b_Y(N)}$ 控制（这里 $C$ 仅表示常数）。所以
$$
 \begin{aligned}
 L_E(N)-L_E(Y)&\ge (c_0/2)b_Y(N)-O(\mathcal D),\\
 |L_E(N)-L_E(Y)|&\lesssim b_Y(N)+\mathcal D .
 \end{aligned}
$$
将中心概率恢复成原质量并加回尾列，$L_E(Y)$ 的两处常量精确消去，得到
$$
 \mathcal E\ge\mathcal E_c-O(\tau)\mathcal L_c
  +p_0\sum_{\rm tail}\pi_j[z_jK_X(N_j)+(c_0/2)b_Y(N_j)] .
$$
先按 $B_*=H$ 的常数固定 $\tau_0$ 吸收，再为大尾情形选固定 $B_*$。所以所有情形都有 (4) 所需余量。不要求每个斜率有下界。

## 4. 回到真实表

L13f (2) 实际给出 $\sum\pi_j/z_j\le (1+O(k^2))V_0$ 和
$v_{\rm act}\ge n\sigma-O(k^2)$。将 $z_j$ 一齐乘 $1+C k^2$，并把 $v_{\rm act}$ 提至至少 $n\sigma$，用上述论证后换回，代价至多 $O(k^2)\mathcal L$，足够小即吸收。所取 $D$ 是保留负列的一份可行试探，不要求它最大化原 (3)；按 L13 §1 先极小化包罚再固定对偶阵时，真实极大点只会更优。

其余同组配平列仍使用原试探；其余量由 L13b (2) 和 L13 (6) 控制。(4) 取代 L13f (11)、(12)、(14)，在真实 $R\succeq0$ 上由 L08g (9) 得 $k^{t-2}\|C-Q\|_t^t\lesssim\mathcal E$。保留负槽用 $b_X(D^*)$ 与 $K_Y(D^*)$；所有列带绝对质量的和按 L13 (7) 由主式加配平余量控制。故 L13 (9) 的主槽配对损失为相对 $O(k^{1/t})$，L08g §3 的迹余差损失为相对 $O(k^2)$。按 L13f 末段吸收，得原下界。此处还原的是同一个真实表，不是各虚拟表分别取范数再相加。

**适用边界。** 本稿中 (1) 是实标量引理，(5) 是逐组主式输入，(6) 的精确相等依赖 $K=2$。对更高参数，须控制核的补偿余差、真实参数与虚拟参数的偏移及各主式常数；仅靠 $\omega$ 配齐不能直接声称一般指数成立。

