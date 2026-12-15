# L14b：短行低谱换权与不等行锚的恢复

采用 [L14a](L14a-harmonic-main-form.md) §4 的全部记号和条件，
另定 $\sum v_i$ 有固定上界。已经按该节选择酉规范，使 (8)–(9) 成立。
写 $w_j=p_0\pi_j$。固定 $0<\gamma<1$ 充分小，将正列分成
$$
 I=\{j:s_j\ge\gamma z\},\qquad II=\{j:s_j<\gamma z\}.
$$
记 $N_j=X_j O_j,\ X_j=(N_jN_j^*)^{1/2}\succeq0$，奇异时也把 $O_j$ 延为酉阵。
在 $I$ 上记 $\Phi_j=\|Y^{q/2}(O_j-I)\|_2^2$（式内 $I$ 指单位阵）。
**结论**：
$$
 \begin{aligned}
 B&=\mathcal L(C-mQ)+c\,\|(cP)^{t/2}-Q^{t/2}\|_2^2,\\
 B+\sum_{I} w_j\Phi_j+\sum_{II}w_j z\,b_X(N_j)&\lesssim E,\\
 Q&\preceq 4P+E_1,\qquad E_1\succeq0,\qquad
                  \operatorname{tr}E_1^t\lesssim E .             \tag{1}
 \end{aligned}
$$
常数只依赖 $K,\kappa$ 及上述固定上界；**不含行比参数 $c$、单列质量、
角度、维数或谱隙**。若另有 $0<d\le1$ 且
$\left(\begin{smallmatrix}P&d C\\d C^*&Q\end{smallmatrix}\right)\succeq0$，
还得到
$$
                    d^{t-2}\|C-mQ\|_t^t\lesssim E .             \tag{2}
$$
本稿只证主式余量的这些推论；未主张原题已解。经典推导，未 Lean。

## 1. 单向换权：不能预设 $Q\lesssim P$

写 $L=C^*X-J_q(Y)$，按 L14a (9) 有
$$
 |\langle L,H\rangle|\lesssim
 \sqrt E\left[(\operatorname{tr}Q(HH^*+H^*H))^{1/2}
                  +E^{1/(2t)}\|H\|_q\right] .                 \tag{3}
$$
令 $A_i=1_{(2^i,2^{i+1}]}(Q),\ B_i=1_{[0,2^{i+1}]}(P)$，对 $u>0$ 写
$$
 T_u=\sum_i Q^u A_i B_i,\qquad
 Z=\sum_i\operatorname{tr} Q^t A_i B_i .
$$
此处谱档 $B_i$ 与 L14a 的配平形状无关。若 $0<u<t/2$，
$$
                         \|T_u\|_{t/u}^{t/u}\lesssim_{t,u} Z . \tag{4}
$$
确实对阈值 $v>0$，所有 $2^{iu}\le c_u v$ 的项之和算子范数至多 $v/2$，
取 $c_u$ 小，由几何级数。故大于 $v$ 的奇异值个数至多
$4v^{-2}\sum_{2^{iu}>c_u v}\|Q^u A_i B_i\|_2^2$，用了左谱档正交。
乘 $(t/u)v^{t/u-1}$ 积分，由 $t/u>2$ 得 (4)。
另一方面
$$
 (Q^{1/2}-T_{1/2})^*(Q^{1/2}-T_{1/2})
 \preceq\sum_i 2^{i+1}(I-B_i)\preceq 2P .
$$
所以可取 $E_1=2T_{1/2}^*T_{1/2}$，有 $\operatorname{tr}E_1^t\lesssim Z$。

以 $H=T_{K/2}$ 测试。由直算
$\langle J_q(Y),H\rangle=\operatorname{tr}Q HH^*=Z$，
$\operatorname{tr} P H^*H\le2Z$，且 (4) 给 $\|H\|_q^q\lesssim Z$。
故由刚得的换权，$\operatorname{tr}Q H^*H\lesssim Z$。
$H_{yx}$ 只可能在 $x\le2y$ 非零，此时 $|y-cx|/(y+cx)\gtrsim1$。
由 L14a (4) 及 $x^K/\ell(x,y)\lesssim x$，
$$
 |\langle C^*X,H\rangle|\lesssim \sqrt E
          \left(\sum_{x,y}x^K|H_{yx}|^2/\ell(x,y)\right)^{1/2}
 \lesssim \sqrt{E Z} .
$$
结合 (3)，$Z\lesssim\sqrt{EZ}+E^{1/2+1/(2t)} Z^{1/q}$，得 $Z\lesssim E$。
于是 (1) 最后一行成立。这一步不用 $B\lesssim E$。

## 2. 公共形状处的标量严格性

置
$$
 \mathcal A=\mathcal L(C)-2h\langle CY,X\rangle
                  +l z F(X)+e F(Y).
$$
断言 $\mathcal A\asymp B$。配方，取
$(C_*)_{xy}=h(xy)^{K/2}\langle e_x,f_y\rangle/\ell(x,y)$，
其中 $e_x,f_y$ 为两谱基。令 $r=cx/y$，$L_c(r)=\ell(r,c)$。
则
$$
 \mathcal A=\mathcal L(C-C_*)+
 c\sum_{x,y}y^t|\langle e_x,f_y\rangle|^2
     \left[\frac l c r^t+\frac e c-\frac{G(c)^2 r^K}{L_c(r)}\right].
                                                               \tag{5}
$$
方括号在 $r=1$ 同值同导为零，因 $L_c(1)=G(c)$ 且
$K G(c)-\partial_1\ell(1,c)=G(c)+c G'(c)$。
在 $0<r<\infty$ 任意紧区间上至二阶导收敛到
$(r^t+K)/t-r$。又 $L_c(r)\ge r^{K-1}$，
故 $r\to0,\infty$ 两尾也一致，方括号 $\asymp(r^{t/2}-1)^2$。
同理
$$
 L_c(r)\left(G(c)r^{K/2}/L_c(r)-1\right)^2\lesssim(r^{t/2}-1)^2;
$$
在 $1$ 附近用微分，尾部用左边 $\lesssim r+L_c(r)$。
乘同样的谱权即 $\mathcal L(C_*-mQ)\lesssim c\,\|(cP)^{t/2}-Q^{t/2}\|_2^2$，
于是得断言。

因 $D$ 是 L14a (3) 的改权极大点，且扣掉的 $K_Y$ 项非负，
用 $D=Y$ 的试探值可得
$$
 E\ \ge\ \mathcal A+\sum_j w_j R_j,\qquad
 R_j=\eta z[F(N_j)-F(X)]-2\langle CY,N_j-X\rangle .           \tag{6}
$$
确实 $K_Y(Y)=0$，公共形状时两组的质量差为 $h$，由
$Kh-D_Y=te,\ Khz-D_X=tlz$ 得 (6)；正列 $K_X$ 和配平余量均非负。
尚不能把 $R_j$ 当作非负量。

## 3. 正列的误差估计

写 $D_0=CY-zJ_q(X)$。对任意 $H$，
$$
 |\langle D_0,H\rangle|\lesssim\sqrt B
   \left[(\operatorname{tr}P(HH^*+H^*H))^{1/2}
          +(B+E)^{1/(2t)}\|H\|_q\right].                      \tag{7}
$$
先看 $(C-mQ)Y$，用 $y^K/\ell(x,y)\lesssim y$ 及 §1 的换权。
余项为 $m[J_q(Y)-J_q(mX)]$，
$b_{mX}(Y)\lesssim B/c$。如 L14a (9) 积分 Hessian，得到
$m\sqrt{B/c}$ 乘
$(c\operatorname{tr}P(HH^*+H^*H))^{1/2}+(B/c)^{1/(2t)}\|H\|_q$；
由 $m=c^{K/2}$，满足 (7)。

对 $II$ 用
$R_j=\eta z b_X(N_j)-2\langle D_0,N_j-X\rangle$；
由 (7) 和 Young，
$$
 R_j\ge(\eta/2)z b_X(N_j)-C_1(B+E)/z .
$$
其中 $q$ 次项的损失用 $z^{-1/(q-1)}\le z^{-1}$。
因为 $\sum w_j/s_j\lesssim1$，此组总负误差至多 $O(\gamma)(B+E)$。

对 $I$ 写 $U_j=X_j-X,\ G_j=b_X(X_j)$。
下略 $j$，先列出相位的两个基本界：
$$
 \begin{aligned}
 \|Y(O^*-I)\|_q^q+\operatorname{tr}Q[
           Y(O^*-I)(O-I)Y+(O-I)Y^2(O^*-I)]&\lesssim\Phi,\\
 \|O Q O^*-Q\|_t^t&\lesssim\Phi .
 \end{aligned}                                                 \tag{8}
$$
确实 $\|Y^{q/2}(O^*-I)\|_2^2=\Phi$，对 $Y^u(O^*-I)$
在 $u=0,q/2$ 间用三线，得首项；第一侧的二次权恰为 $\Phi$。
另一侧在 $Y$ 谱基用加权 Young
$y_i^{q-2}y_j^2\le (1-2/q)y_i^q+(2/q)y_j^q$（此处 $y_i$ 是 $Y$ 的谱值）。
第二行由同样插值在 $u=q-2$ 处及三角不等式。

将 $N-X=X(O-I)+U+U(O-I)$ 代入 (6)。
第一部分 $-2\langle CY,X(O-I)\rangle$ 为
$\Phi-2\langle L,Y(O^*-I)\rangle$，故其与 $\Phi$ 的差按 (3)、(8) 至多
$$
          O(\sqrt E)[\,\Phi^{1/2}+E^{1/(2t)}\Phi^{1/q}\,] .
                                                               \tag{9}
$$
第二部分连同 $F$ 之差由凸性至少为 $-2|\langle D_0,U\rangle|$，
损失按 (7) 至多
$O(\sqrt B)[G_j^{1/2}+(B+E)^{1/(2t)}G_j^{1/q}]$。
在第三部分按 $C=(C-mQ)+mQ$ 拆开。前者的损失至多
$$
       O(\sqrt B)[G_j^{1/2}+(E+\Phi)^{1/(2t)}G_j^{1/q}],
                                                               \tag{10}
$$
因为如 (7) 的第一项，右权用 $Q$ 或 $OQO^*$，可按 (1) 最后一行和 (8)
改到 $P$，并有 $\|U\|_q^q+\operatorname{tr}P U^2\lesssim G_j$。
后者的损失至多
$$
 O(m)\Phi^{1/2}(\operatorname{tr}Q U^2)^{1/2}
 \lesssim m\Phi^{1/2}
       [\sqrt{cG_j}+(B/c)^{1/(2t)}G_j^{1/q}].                 \tag{11}
$$
首步在 $\operatorname{tr}Y^{q-1}U(O-I)$ 中将 $Y^{q/2}$ 分给相位，
另一个 $Y^{(q-2)/2}$ 分给 $U$。次步由
$\|Q-cP\|_t^t\lesssim B/c$（L08g (3) 的谱幂比较）和 Hölder。

写 $T=\sum_{I} w_j\Phi_j$。有
$\sum w_j s_j G_j\lesssim E,\ \sum w_j/s_j\lesssim1,\ \sum w_j=O(1)$。
故 (9) 的和为 $O(\sqrt{ET}+E^{1/2+1/(2t)}T^{1/q})$；
(10) 和第二部分的总损失为
$$
                O(\sqrt B)\,[\sqrt E+(B+E+T)^{1/(2t)} E^{1/q}] .
$$
这由 $1/q+1/(2t)=1/2$ 和加权 Hölder，分别取 $s_jG_j$、
$1/s_j$ 和 $B+E+\Phi_j$，再用总质量有界。
(11) 的首项和为 $O_\gamma(\sqrt{ET})$，因 $s_j\ge\gamma z$ 且 $m\sqrt c=\sqrt z$；
第二项和至多
$$
 C m(B/c)^{1/(2t)} T^{1/2} E^{1/q}
                 \left(\sum_I w_j s_j^{-K}\right)^{1/(2t)}
 \ \lesssim_\gamma\ B^{1/(2t)} T^{1/2} E^{1/q}.
$$
确实 $1/2+1/q+1/(2t)=1$，
$\sum_I w_j s_j^{-K}\lesssim(\gamma z)^{-(K-1)}$，
$m c^{-1/(2t)} z^{-(K-1)/(2t)}=c^{1/2-1/(2t)}\le1$。

先将 $\gamma$ 固定得充分小，吸收 $II$ 的 $O(\gamma)B$；
其余列出的各个损失均为总次数一的乘积且含正次数的 $E$，
可用 Young 化为任意小倍 $B+T$ 及固定倍 $E$。代回 (5)–(6) 即得 (1)。

## 4. 交叉差的高次范数

取 $C_0=m(cP)^{1/2}Q^{1/2}$。由双谱标量比较
$\mathcal L(C_0-mQ)\lesssim B$：令 $r=cx/y$ 同 §2，
只需 $L_c(r)(\sqrt r-1)^2\lesssim(r^{t/2}-1)^2$。
还有
$\|C_0-mQ\|_t^t\lesssim m^t B/c$，
用 $C_0-mQ=m((cP)^{1/2}-Q^{1/2})Q^{1/2}$、
[L08j](L08j-all-orthogonal.md) (3) 前后的两谱基估计和三线；
具体地 $D=(cP)^{1/2}-Q^{1/2}$ 满足
$\|D\|_{2t}\lesssim(B/c)^{1/(2t)}$ 和
$\|D Q^{(t-1)/2}\|_2\lesssim(B/c)^{1/2}$，在右幂 $1/2$ 处插值。

由额外半正定条件，$d(C-C_0)=P^{1/2}L_0 Q^{1/2}$，$\|L_0\|_{\rm op}\le2$。
对后者两侧谱幂作三线得
$$
 \|d(C-C_0)\|_t^t
 \lesssim\|P^{(t-2)/4}\,d(C-C_0)\,Q^{(t-2)/4}\|_2^2
 \lesssim d^2\mathcal L(C-C_0).
$$
确切地插值 $P^{u t/4}L_0 Q^{u t/4}$，两端取 $u=0,1$，
目标为 $u=2/t$。
合并两部分即得 (2)。
