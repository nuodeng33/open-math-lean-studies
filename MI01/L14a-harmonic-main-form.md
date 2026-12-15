# L14a：短行混合主式、可预扣的亏量及下行锚

本稿把 [L14](L14-short-row-stieltjes.md) 用在一个仅下行有负槽的混合主式。
**结论只针对主式**。固定 $K\ge2,\ t=K+1,\ q=2t/K,\ p=2t/(t+1),\
\eta=K/t$，并用 L14 的 $G,c,z=c^t,h,e,l$，其中 $c$ 充分小。写
$$
 m=c^{K/2},\quad F(N)=\operatorname{tr}|N|^q,\quad
 b_D(N)=F(N)-F(D)-q\operatorname{Re\,tr} J_q(D)^*(N-D).
$$
$J_q$ 将奇异值取 $q-1$ 次幂。设 $P,Q\succ0$ 同阶，$X=P^{K/2},Y=Q^{K/2}$，
$C$ 任意同阶复阵，定义
$$
 K_X(N)=F(X)/t+\eta F(N)-\operatorname{tr}P NN^*,\qquad
 L_E(N)=\eta[z F(N)+F(Y)]-2\operatorname{Re\,tr}C^* N Y,
$$
$$
 K_Y(N)=F(Y)/t+\eta F(N)-\operatorname{tr}Q NN^*,\qquad
 L_G(N)=\eta[z F(X)+F(N)]-2\operatorname{Re\,tr}C^* X N^* .
$$
采用 [L08k](L08k-dominant-row.md) (2)–(3) 的形状记号和估计；
尤其 $K_X\ge0$，$N\succeq0$ 时 $K_X(N)\asymp b_X(N)$。
若基点 $D$ 非自伴，$b_D(D+H)$ 等价于
$F(H)+\operatorname{tr}|D^*|^{q-2}HH^*+\operatorname{tr}|D|^{q-2}H^*H$。
另可用一阶余差准三角，即
$b_D(A)\lesssim b_D(B)+b_B(A)$，由这条等价和 L08k (3) 得到。

## 1. 主式与命题

记
$$
 \ell(x,y)=[x,y]v^K,\qquad
 D_X=cz\,\partial_1\ell(1,c),\qquad D_Y=c^2 G'(c),\qquad
 \mathcal L(C)=\sum_{x,y}\ell(x,y)|C_{xy}|^2.
$$
谱对用 $P,Q$ 的谱基，按重数求和。令 $0<n\le2,\ p_0=n+h$，给定
$\tau\in(0,1],\ \pi_j>0,\ \sum\pi_j=1,\ s_j>0$，满足
$$
   n\le(1+\epsilon)\tau,\qquad
   \sum_j \pi_j/s_j\le(1+\epsilon)/p_0 .                 \tag{1}
$$
定义
$$
 \begin{aligned}
 E_0={}&\mathcal L(C)-[D_X F(X)+D_Y F(Y)]/t\\
    &+p_0\sum_j\pi_j[s_j K_X(N_j)+L_E(N_j)]
            +n[\tau K_Y(D^*)-L_G(D^*)].
 \end{aligned}                                                 \tag{2}
$$
$N_j$ 任意。令 $\delta_0>0$ 是仅依赖 $K$ 的充分小固定数，置
$\tau'=(1-\delta_0)\tau$。$D$ **不是**按 $\tau$ 取极值，而按 $\tau'$ 取极值：
$$
 U=(D^*D)^{1/K},\quad M=\tau' Q+(1-\tau')U,\qquad DM=XC .         \tag{3}
$$
这是 $\tau' K_Y(D^*)-L_G(D^*)$ 的唯一极大点，因含
$-(1-\tau')\eta F(D)$ 的严格凹强制性及一阶条件。

**主式下界。** 有仅依赖 $K$ 的 $\delta>0$，当 $c,\epsilon$ 充分小时，
$$
 \begin{aligned}
 E_0\ge\delta\Bigg[&
   p_0\sum_j\pi_j s_j K_X(N_j)+
   n\|U^{t/2}-Q^{t/2}\|_2^2\\
  &+\sum_{x,y}\ell(x,y)
          \left(\frac{y-cx}{y+cx}\right)^2 |C_{xy}|^2
                   \Bigg] .                                   \tag{4}
 \end{aligned}
$$
去除 $s_j K_X$ 的固定比例前后都可用 (4) 的证明。
常数不要求 $n$ 有正下界，也不要求任何 $s_j$ 有正下界。

## 2. 改权的精确账本

先扣除 $\delta_0 p_0\sum\pi_j s_j K_X(N_j)$ 及
$\delta_0 n \tau K_Y(D^*)$；余下正系数 $s_j'=(1-\delta_0)s_j$。
按 (3)，负槽的非恒定项除以 $n$ 后取值为
$$
 \sum_x x^K C_x M^{-1} C_x^*+\frac{1-\tau'}t\operatorname{tr}U^t ,
$$
$C_x$ 为相应行。记
$$
 R_1^t=\frac{Y(eQ+n M)Y}{n+e},\qquad
 \mathcal J=\frac{n(1-\tau')}t
   \operatorname{tr}(U^t+K Q^t-tQ^K U),\qquad
 R=K-tl/p_0.
$$
按双谱标量比较，$\mathcal J\gtrsim n\|U^{t/2}-Q^{t/2}\|_2^2$，
常数可依赖已固定的 $\delta_0$。公式
$$
 D_X+Knz=p_0Rz,\quad Kh-D_Y=te,\quad p_0(1+R)=t(n+e)
$$
由齐次性及定义直接得。故余下式子恰为
$$
 \begin{aligned}
 \mathcal J+\sum_x C_x[\ell(x,Q)+n x^K M^{-1}]C_x^*
 +p_0\sum_j\pi_j\Big[
 &\{(s_j'-zR)F(X)+(1+R)\operatorname{tr}R_1^t\}/t\\
 &+\eta(s_j'+z)F(N_j)-s_j'\operatorname{tr}P N_jN_j^*
                              -2\operatorname{Re\,tr} C^* N_jY\Big].
 \end{aligned}                                                  \tag{5}
$$
例如 $\mathcal J+(n+e)\operatorname{tr}R_1^t$ 等于
$[(Kp_0+n\tau'-D_Y)\operatorname{tr}Q^t+n(1-\tau')\operatorname{tr}U^t]/t$。
这里改权为夹乘 $Y M Y$，不是在 $Q$ 的谱基里对 $U$ 逐项取幂。

## 3. 一次谐分摊，所有谱对同时成立

取 $s=p_0(1-\delta_0)/(1+\epsilon)$。写
$Z_j=s_j'/z,\ Z=s/z$；则 $\sum\pi_j/Z_j\le1/Z$。在 (5) 的
$F(X),\operatorname{tr}R_1^t$ 系数中可将 $R$ 换成任何均值为 $R$ 的 $r_j$。
使用 [L08h](L08h-harmonic-splitting.md) (6)。入口条件是
$$
     -1<R<Z-Z^t/(1+Z)^K .
$$
左式由 $p_0(1+R)=t(n+e)$；右式正是 L14 的 $\lambda>0$，
因 $(s-z R)-s^t/(s+z)^K=t\lambda/p_0$。
故有某个 $D_0>0$ 可用（**不需要** $D_0$ 一致离零）。
得到 $1+r_j>0,\ s_j'-zr_j>0$。
在 $P,R_1$ 双谱基上记 $x,y_1$ 为谱值。用
[L08g](L08g-resolvent-orthogonal.md) §2 同一三线插值及 Young，
(5) 中方括号的前四项之和至少为 $\sum_{x,y_1}d_j(x,y_1)|(N_j)_{x y_1}|^2$，其中
$$
 d_j(x,y_1)=(s_j'+z)^\eta
                  ((s_j'-zr_j)x^t+(1+r_j)y_1^t)^{1/t}-s_j'x.
$$
插值系数对 $x^t,(y_1/c)^t$ 分别为
$(s_j'-zr_j)/(s_j'+z),\ z(1+r_j)/(s_j'+z)$，和为一。
L08h (6) 恰给 $d_j>0,\ \sum\pi_j/d_j\le1/d_*$，
$d_*$ 用 $s,R$ 代替 $s_j',r_j$。逐 $j$ 配方后，(5) 至少为
$$
 \mathcal J+
 \sum_x C_x\big[\ell(x,Q)+n x^K M^{-1}
                -p_0 Y d_*(x,R_1)^{-1}Y\big] C_x^* .            \tag{6}
$$

取
$$
 J=(Q/x)^t,\qquad W=Y M Y/x^t\succeq\tau'J.
$$
对 (6) 中方括号作合同 $xY^{-1}(\cdot)Y^{-1}$，三项依次变为
$\mathscr H(J), n W^{-1},-\phi(\lambda I+eJ+nW)$。最后一项是因为
$$
 (d_*(x,R_1)/x+s)^t=(s+z)^K
       [s-zR+t(eJ+nW)/p_0].
$$
取 $\delta_0,\epsilon$ 充分小，使 $(1+\epsilon)/(1-\delta_0)\le1+\varepsilon_0$
（L14）；该稿 (1) 即给 (4)，用到
$|(y^t-(cx)^t)/(y^t+(cx)^t)|\ge |(y-cx)/(y+cx)|$。
没有令 $\tau'$ 与 $\tau$ 混同，也未同时对角化 $W$ 与 $J$。

## 4. 同组配平与锚的选择

在 (2) 外允许再加非负项
$$
 E_{\rm pair}=\sum_i v_i\big[r_i K_Y(B_i)+
                \eta b_{N_0}(B_i)+\tau K_Y(N_0)\big],\qquad
 N_0=J_p(C^* X),\qquad v_i,r_i>0 .                              \tag{7}
$$
这恰是每个质量 $v_i$ 的正下弱槽 $B_i$ 与负下弱槽 $N_0$ 相配的贡献，
因为 $J_q(N_0)=C^*X$，
$L_G(B_i)-L_G(N_0)=\eta b_{N_0}(B_i)$。
允许 $i$ 与 (2) 的列来自同一实际列的不同份额。本节另假设
$$
             \tau\ge\kappa>0,\qquad n+\sum_i v_i\ge\kappa .
$$
令 $E=E_0+E_{\rm pair}$。可同步选上行酉规范，使
$$
             b_Y(N_0)+b_Y(D^*)+\sum_i v_i b_Y(B_i)
                 \lesssim_{\kappa,K} E,                        \tag{8}
$$
最后一项需要 $\sum_i v_i$ 有固定上界。这里 (2)、(7) 同时允许
$P\mapsto U_0 P U_0^*, C\mapsto U_0 C,\ N_j\mapsto U_0 N_j$，
$B_i,N_0,D^*$ 右乘 $U_0^*$，其余数据不变。
特别地 $D,N_0$ 的定义和 (4) 在这种酉变换下保持。

若 $\sum v_i\ge\kappa/2$，按 (7) 使 $N_0\succeq0$，有 $b_Y(N_0)\lesssim E$。
否则 $n\ge\kappa/2$，按 (4) 使 $D^*\succeq0$，由 $U=(D^*D)^{1/K}$
得 $b_Y(D^*)\lesssim E$。
为恢复另一个，记 $L=C^*X-J_q(Y)$。两式恒等：
$$
 L=J_q(N_0)-J_q(Y)
   =\tau'Q(D^*-Y)+(1-\tau')(J_q(D^*)-J_q(Y)).
$$
对已得 $b_Y(\cdot)\lesssim E$ 的一项，用对应式有
$$
 |\langle L,H\rangle|
 \lesssim E^{1/2}
 \left(\operatorname{tr}Q(HH^*+H^*H)+E^{1/t}\|H\|_q^2\right)^{1/2},
                                                               \tag{9}
$$
$\langle\cdot,\cdot\rangle$ 为实 Hilbert–Schmidt 配对。事实上沿线段积分
$F$ 的 Hessian，对两个方向用该正半定二次型的 Cauchy；
方向 $H$ 的二阶导由 $b$ 的等价式及 L08k (3) 控制，
另一方向积分恰是两个反向一阶余差之和，二者等价。
$Q$ 的线性项则直接用 Cauchy。
将另一式与未知形状减 $Y$ 配对，利用 $1-\tau'\ge\delta_0$，
左边至少为该一阶余差的固定倍，右边由 (9) 和 Young 吸收。
最后用 (7) 和准三角得 (8)。

**边界。** (4)、(8) 尚未涉及真实主槽的偏差，也没有估计
$\operatorname{tr}\left(\begin{smallmatrix}P&dC\\dC^*&Q\end{smallmatrix}\right)^t$
的高阶迹余项；不可只据本稿宣布原下界。
