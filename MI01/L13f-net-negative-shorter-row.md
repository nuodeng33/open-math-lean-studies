# L13f：近正交真下界的半区定理，净负在短行时不再限制抵消量

**定理。** 固定 $3/2\le p<2,\ q=p/(p-1),\ K=2/(q-2),\ t=K+1,\ 0<\delta\le1$。任取有限相容的两块行、任意多块列的复矩形块阵 $T$，令
$$
 C_{\rm orig}=(\|T_{ij}\|_p),\qquad V=J_p(C_{\rm orig}),\qquad
 M=(VV^\top)^{1/K}=\begin{pmatrix}A&k\\ k&B\end{pmatrix}.
$$
$J_p$ 将非零奇异值换成其 $p-1$ 次幂，零不变。假设 $V$ 的两行非零、长度比在 $[\delta,\delta^{-1}]$，余弦 $h$ 充分小（仅依赖 $p,\delta$）。按行交换使第一行不短于第二行，即 $A\ge B$。若
$$
              \sum_{j:\ |V_{1j}|\le |V_{2j}|} V_{1j}V_{2j}\ \ge0,
 \qquad\text{则}\qquad \boxed{\ \|T\|_p\ge\|C_{\rm orig}\|_p\ } .
 \tag{1}
$$
此和计入的是**长行作为弱槽**的列，故允许任意大小的合法净负质量落在短行作为弱槽的另一组，且两组都可含负槽。不要求负槽对应原零块、满足局部小缺口、或有任何列质量与谱隙下限。行长关系由二阶正矩阵幂的正差商直接决定。等模混合列也可任分组，只须长行作弱槽一组的和非负。$h\ge0$ 由 $VV^\top=(C_{\rm orig}C_{\rm orig}^\top)^{p-1}$ 保证。原表行长比在正紧集、余弦充分小时可通过同一恒等式转移条件，分组与净质量仍按 $V$ 计算。

本稿用 [L13e](L13e-stieltjes-transfer.md) 的**非交换**比较，不把两种右 Gram 当成同时对角。经典证明，未 Lean，不主张首创。未据此解决净负在较长行、一般夹角或原猜想全域。

## 1. 化为净负质量与一份公共负试探

按 [L13](L13-signed-near-orthogonal.md) §§1–2，最大行长归一，补零成同阶。$h=0$ 用逐行比较。下设 $h>0$。$E$ 组为 (1) 中的混合列，$G$ 组为其余混合列。对 $E$ 定义
$$
 \rho_j=\frac{V_{1j}V_{2j}}{(VV^\top)_{12}},\quad
 z_j=\frac{A V_{1j}}{k V_{2j}},\qquad m_j=\frac{B V_{2j}}{k V_{1j}} ;
$$
对 $G$ 交换两行。$\rho_j/z_j>0$，负列 $-1\le z_j<0$，因为 $C_{\rm orig}=MV\ge0$。$|m_j|\gtrsim1/k$，$m_j z_j=AB/k^2$，$\sum|\rho_j|\lesssim1$。纯轴另计。沿用 [L13b](L13b-balanced-signed-window.md) §1：正形状已固定，先极小化带负槽包罚的目标，再固定该点的对偶测试阵
$$
 R=\begin{pmatrix}A P&k C\\ k C^*&B Q\end{pmatrix}\succeq0,\qquad
 X=P^{K/2},\quad Y=Q^{K/2}.
$$
$C$ 专指交叉测试块。按 L13 (3)，此时真负槽是固定 $R$ 后 $\Psi$ 的极大点，故负槽可另选并可取分额平均；不要求负试探的范数为一。以下不再改动此 $R$，只作同步酉规范。

记
$$
 H=(VV^\top)_{12}/k,\qquad a=A/B,\quad G=G_K(a)=\frac{a^K-1}{a-1},\quad
 \omega=aG_K'(a)/G,\quad c_0=K/t .
$$
$G$ 作数时不指列组。$\sum_E\rho_j,\sum_G\rho_j$ 都非负时用 [L08j](L08j-all-orthogonal.md) 的带符号推论。因此只需
$$
 \sum_G\rho_j=-n<0,\quad \sum_E\rho_j=p_0=1+n .
$$
在各组内配平正负，按 L13b (2) 使用无罚交叉最优负试探，取得非负项 $\mathcal P_{\rm pair}$。保留 $E$ 中正质量 $p_0\pi_j$、$G$ 中负质量 $\gamma_\ell$，其中 $\sum\pi_j=1,\ \sum\gamma_\ell=n$。按 L13b §2 的谐预算及 Cauchy–Schwarz，
$$
 \sum \pi_j/z_j\le (1+O(k^2))/(a G p_0),\qquad
 n\le B_0=\frac{\|V_1\|_2^2}{BH}=\frac{a^K}{G}+O(k^2),\qquad
 n^2/B_0\le v_{\rm act}:=\sum\gamma_\ell |z_\ell|\le n .
 \tag{2}
$$
$\|V_1\|_2$ 是第一条标量行长。只用未配掉的正质量作分摊。若 $n-v_{\rm act}$ 充分小，[L13d](L13d-signed-zero-neighborhood.md) 已证。余下假设此差离零，故
$$
 \sigma=nG/a^K,\quad v=n\sigma,\quad
 0<c\le\sigma\le1-c,\quad v_{\rm act}\ge v-O(k^2).
$$
常数仅依赖固定参数。先用 $v$，末节还原。

记 $F(N)=\operatorname{tr}|N|^q$，$b_X(N)$ 为其减去 $X$ 处一阶切平面的余差，
$$
 K_X(N)=F(X)/t+c_0 F(N)-\operatorname{tr}P NN^*,\qquad
 L_E(N)=c_0(F(N)+F(Y))-2\operatorname{Re\,tr} C^*NY ,
$$
$L_G$ 交换 $X,Y$ 和 $C,C^*$。取 $P$ 的谱基，$x$ 为谱值（按基向量计数），$C_x$ 等表示行向量。设
$$
 \ell(x,y)=y^{K-1}G_K(a x/y)/G\asymp(x+y)^{K-1},
 \qquad \ell_x=\ell(x,Q),\qquad \overline N=\sum\pi_j N_j ,
$$
$N_j$ 为保留正弱槽。以同一 $D^*$ 作所有保留负弱槽试探，L13b (1) 的主式除去配平部分，暂用 $v$ 后为
$$
 \begin{aligned}
 \mathcal E={}&\sum_x C_x\ell_x C_x^*
   -[\omega F(X)+(K-1-\omega)F(Y)]/t\\
 &+p_0\sum_j\pi_j[z_j K_X(N_j)+L_E(N_j)]
                 +v K_Y(D^*)-n L_G(D^*) .
 \end{aligned}\tag{3}
$$
选 $D$ 使最后两项之和最大。它的可变部分除以 $n$ 是
$$
 2\operatorname{Re\,tr}D^* X C-\sigma\operatorname{tr}D Q D^*-(1-\sigma)c_0F(D).
$$
这是严格凹、无穷远趋负无穷的函数。唯一极大点满足
$$
 U=(D^*D)^{1/K},\quad M_0=\sigma Q+(1-\sigma)U,\qquad
                D M_0=X C .\tag{4}
$$
以下先设 $P,Q\succ0$。对任意给定 $P,Q,C$ 证明一组无最小谱值依赖的界后，末节按连续性传回原来的半正定点。由 $\operatorname{tr}D U D^*=\operatorname{tr} U^t=F(D)$，极大值（上述除以 $n$ 后的可变部分）恰为
$$
        \sum_x x^K C_x M_0^{-1} C_x^*+\frac{1-\sigma}{t}\operatorname{tr}U^t .
$$

## 2. 改变右侧谱权，保留精确 Jensen 余量

令
$$
 \begin{gathered}
 Z=a G p_0,\qquad R_*=(\omega+Kn)/p_0,\qquad
 \mu=1+\omega+tn=p_0(1+R_*),\\
 Q_1^t=\frac{(1+\omega+tn\sigma)Q^t+tn(1-\sigma)Y U Y}{\mu},
 \qquad Y_1=Q_1^{K/2},\\
 \mathcal J=\frac{n(1-\sigma)}t
    \operatorname{tr}(U^t+K Q^t-t Q^K U),\qquad
 \mathcal A_x=\ell_x+n x^K M_0^{-1}.
 \end{gathered}
$$
$\mathcal J\asymp\|U^{t/2}-Q^{t/2}\|_2^2\ge0$，由双谱基上的标量一阶余差比较。并有
$$
             \|Q_1^{t/2}-Q^{t/2}\|_2^2\lesssim\mathcal J . \tag{5}
$$
确实令 $c=(1+\omega+tn\sigma)/\mu$，取横条 $D_1=[\sqrt c\,Q^{t/2},\sqrt{1-c}\,YU^{1/2}]$，$D_2$ 将 $U$ 换成 $Q$。左绝对值之差的 Hilbert–Schmidt 范数平方至多 $2\|D_1-D_2\|_2^2$，用自伴膨胀和绝对值函数在双谱基中的标量 Lipschitz 界即可。再用 $y^K(\sqrt r-\sqrt y)^2\lesssim(r^{t/2}-y^{t/2})^2$。

按 [L08h](L08h-harmonic-splitting.md) §3 的单组分裂，取 $r_j$ 使 $\sum\pi_j r_j=R_*$，记
$$
 \theta_j=\frac{z_j-r_j}{1+z_j},\quad
 \Phi_j(x,y)=(\theta_j x^t+(1-\theta_j)y^t)^{1/t},\quad
 d_j=(1+z_j)\Phi_j-z_j x,\quad
 \Lambda(x,y)=\sum\pi_j/d_j(x,y).
$$
$d_*(x,y)$ 表示同一公式将 $(z_j,r_j)$ 换成 $(Z,R_*)$。具体地，有
$$
 \begin{gathered}
 1+r_j\gtrsim1,\quad |r_j|\lesssim1,\quad z_j-r_j\gtrsim z_j,\quad
 d_j\gtrsim x+y,\qquad d_*\asymp x+y,\\
 \Lambda^{-1}\ge d_*-O(k^2)(x+y)\Delta^2,\quad
 0\le d_j+r_j x-(1+r_j)y\lesssim d_j\Delta^2,\qquad
                   \Delta=|x-y|/(x+y).
 \end{gathered}\tag{6}
$$
说明：分裂入口的严格条件 $(1+Z)^{t-1}(Z-R_*)>Z^t$ 已由 L13d §2 对 $\sigma\in[0,1]$ 证明。用 (2) 把入口 $1/Z$ 增到 $(1+Ck^2)/Z$，仍可固定 $D_0>0$ 调用 L08h (6)，故 $\Lambda^{-1}$ 至少为扰动入口的 $d$。其相对 $d_*$ 的差按参数微分，在 $x+y=1$ 上为 $O(k^2)$，且在 $x=y$ 的值及一次导数相同，给出所列 $\Delta^2$。其余界由 L08h 末段，尤其当 $z_j$ 大时不声称 $d_j\lesssim x+y$。

取 $P,Q_1$ 双谱基，令
$$
 I_j=\frac{\theta_j F(X)+(1-\theta_j)F(Y_1)}t+c_0 F(N_j)
           -\sum_x (N_j)_x\Phi_j(x,Q_1)(N_j)_x^*\ge0
$$
为 L08g §2 的三线插值余差。下文省略 $d_j,\Lambda,\Delta,d_*$ 的自变量时指 $(x,Q_1)$。直接整理 (3) 得
$$
 \begin{aligned}
 \mathcal E={}&\mathcal J+p_0\sum_j\pi_j(1+z_j)I_j\\
    &+\sum_x\left[C_x\mathcal A_x C_x^*
      -2p_0\operatorname{Re}\big(C_xY\overline N_x^*\big)
      +p_0\sum_j\pi_j (N_j)_x d_j (N_j)_x^*\right].
 \end{aligned}\tag{7}
$$
核对：$F(X)$ 的剩余系数分子 $p_0 R_*-\omega-Kn=0$；右侧常数满足
$$
 \mu\operatorname{tr}Q_1^t+t\mathcal J
    =(1+\omega+Kn+v)\operatorname{tr}Q^t+n(1-\sigma)\operatorname{tr}U^t .
$$
交叉项仍是原始的 $Y$，不是 $Y_1$。

## 3. 非交换 Schur 补

对每个 $x>0$ 证明
$$
        \Lambda^{-1}-p_0 Y\mathcal A_x^{-1}Y
            \ \succeq\ c\,\Delta^2\Lambda^{-1} .\tag{8}
$$
令
$$
 J=(Q/(a x))^t,\qquad
 W=J+\frac{1-\sigma}{\sigma}\frac{Y U Y}{(a x)^t}\succeq J,\qquad u=a^{-t}\le1 .
$$
调用 L13e 的参数 $(t,u,\sigma)$，其中的 $h$ 改记 $h_0$ 以区别行余弦，$z=1+1/Z$。直接代入有
$$
 \begin{aligned}
 aGx\,Y^{-1}\mathcal A_x Y^{-1}
 &=h_0(J)+W^{-1},\\
 \alpha&=(1+Z)^{t-1}(Z-R_*)/Z^t,\qquad
 \mathscr Y:=\beta J+\gamma W
   =(1+Z)^{t-1}(1+R_*) (Q_1/x)^t/Z^t ,\\
 d_*&=Z x[(\alpha+\mathscr Y)^{1/t}-1].
 \end{aligned}
$$
第一行的负槽项用 $W=Y M_0 Y/(\sigma(a x)^t)$ 及 $n=\sigma a^K/G$。第二行可用
$\beta=z^{t-1}a^{t+1}G(1+\omega)/Z^2,\ \gamma=t z^{t-1}\sigma^2 a^{2t}/Z^2$ 核对。$\mathscr Y$ 的中心 $\beta u+\gamma u/\sigma$ 恰对应 $Q_1=xI$。L13e (1) 给 $h_0(J)+W^{-1}\succeq f(\mathscr Y)+c(\mathscr Y-Y_0)^2(1+\mathscr Y)^{-2-1/t}$。右边是同一矩阵的函数，$f(\mathscr Y)\asymp(1+\mathscr Y)^{-1/t}$，后项与 $f(\mathscr Y)\Delta^2$ 可比。先按逆序取逆，再作标量比较得
$$
         p_0 Y\mathcal A_x^{-1}Y\preceq d_*(1-c'\Delta^2).
$$
结合 (6) 即为 (8)：先减小 $c'$，使右侧不超过 $(1-c'\Delta^2/2)\Lambda^{-1}$。此处不能逐谱对同时展开 $Q,U$。

在 (7) 对 $C_x$ 配方，并在同一 $x$ 处按 $d_j$ 作带权方差。记
$$
 C'_x=p_0\overline N_x Y\mathcal A_x^{-1},\qquad e_j=\Lambda^{-1}d_j^{-1}.
$$
由 (8)，$\mathcal E$ 控制以下各非负项之和：
$$
 \begin{gathered}
 \mathcal J,\quad\sum\pi_j(1+z_j)I_j,\qquad
 \sum_x\|(C_x-C'_x)\mathcal A_x^{1/2}\|_2^2,\\
 \sum_{x,j}\pi_j\|((N_j)_x-\overline N_x e_j)d_j^{1/2}\|_2^2,\qquad
 \sum_x\|\overline N_x\Lambda^{-1/2}\Delta\|_2^2 .
 \end{gathered}\tag{9}
$$
这里 $\sum\pi_j e_j=I,\ \sum\pi_j d_j e_j^2=\Lambda^{-1}$，这些函数只涉及 $Q_1$，配方不需与 $\mathcal A_x$ 交换。

## 4. 先恢复锚，再恢复真实交叉块

由 (6)、(9)，
$$
 \sum_j\pi_j\left[z_j K_X(N_j)+K_{Y_1}(N_j^*)+
                    \|(N_j-\overline N)Q_1^{1/2}\|_2^2\right]
      \lesssim\mathcal E .\tag{10}
$$
确切地，(9) 后两项先控制 $\sum_{x,j}\pi_j\|(N_j)_x d_j^{1/2}\Delta\|_2^2$。再用
$$
 (z_j-r_j)K_X(N_j)+(1+r_j)K_{Y_1}(N_j^*)
 =(1+z_j)I_j+\sum_x(N_j)_x[d_j+r_jx-(1+r_j)Q_1](N_j)_x^* .
$$
最后一项的均值按 (6) 已受控。对 (10) 中的右权范数，用 $d_j\gtrsim y$ 及
$\sum\pi_j y(e_j-1)^2\lesssim\Delta^2\Lambda^{-1}$；后式在 $x/y$ 近 $1$ 时因 $d_j/y=1+O(\Delta)$ 一致成立，其余用 $\sum\pi_j d_j e_j^2=\Lambda^{-1}$ 和 $y\lesssim\Lambda^{-1}$。

由 (2) 有概率离零的一批列满足 $z_j\gtrsim1$，故可从中取一列使 (10) 中括号为 $O(\mathcal E)$。同步作上行酉及 $G$ 组输入逆酉，使此锚列 $N_j\succeq0$，所有主形状仍为正半定。此时 $C,\overline N,D$ 同时左乘该酉，$P$ 作相应酉共轭，$U,Q,Q_1$ 不变，(4) 和全部估计保持。由 [L08g](L08g-resolvent-orthogonal.md) (3) 两个 $K$ 的正半定比较，锚列给出
$\|P^{t/2}-Q_1^{t/2}\|_2^2+b_{Y_1}(N_j)\lesssim\mathcal E$。
进而 $\|(\overline N-Y_1)Q_1^{1/2}\|_2^2\lesssim\mathcal E$。对所有列用
$c_0 b_{Y_1}(N_j)=K_{Y_1}(N_j^*)+\|(N_j-Y_1)Q_1^{1/2}\|_2^2$，
再由 (5) 和一阶余差准三角得
$$
 \begin{aligned}
 &\|P^{t/2}-Q^{t/2}\|_2^2+\|P^{t/2}-U^{t/2}\|_2^2+b_X(Y)\lesssim\mathcal E,\\
 & b_Y(\overline N)+\sum_j\pi_j[z_j K_X(N_j)+b_Y(N_j)]\lesssim\mathcal E .
 \end{aligned}\tag{11}
$$

令 $\|D'\|_*^2=\sum_x\|D'_x\ell_x^{1/2}\|_2^2$，与 L08g (7) 的双谱权等价。我们证明
$$
                \|C-Q\|_*^2+\|C-P\|_*^2\lesssim\mathcal E .\tag{12}
$$
由 $\mathcal A_x\succeq\ell_x$，可先换为 $C'$。在 $C'_x$ 中将 $\overline N_x$ 换为 $Y_x$ 的总代价由
$$
 Y\mathcal A_x^{-1}\ell_x\mathcal A_x^{-1}Y
 \preceq Y\ell_x^{-1}Y\lesssim Q
$$
及 (11) 控制。余下差为
$$
 \begin{aligned}
 p_0(Q^K)_x\mathcal A_x^{-1}-Q_x
  =\big[(Q^K)_x-Q_x\ell_x+
       n((Q^K)_x-x^K I_x)
          -n x^K(Q-M_0)_x M_0^{-1}\big]\mathcal A_x^{-1},
 \end{aligned}
$$
$I_x$ 为单位阵的对应行。前两组项用 $\mathcal A_x^{-1}\ell_x\mathcal A_x^{-1}\preceq\ell_x^{-1}$ 和双谱标量比较
$$
 [(y^K-y\ell(x,y))^2+(y^K-x^K)^2]/\ell(x,y)
          \lesssim(x^{t/2}-y^{t/2})^2 .
$$
这是齐次的，在 $x=y$ 两侧二阶消去，轴上有界。

末项不能直接把 $M_0^{-1}$ 当作一致有界。用
$$
 M_0^{-1}\mathcal A_x^{-1}\ell_x^{1/2}
     =(M_0+n x^K\ell_x^{-1})^{-1}\ell_x^{-1/2}.
$$
因为 $M_0\succeq\sigma Q$ 且 $Q+n x^K\ell_x^{-1}\gtrsim x+Q$，右侧算子范数至多 $C x^{-(K+1)/2}$。于是代价至多
$$
 C\sum_x x^{K-1}\|(Q-M_0)_x\|_2^2
   \lesssim \|P^{t/2}-Q^{t/2}\|_2^2+\|P^{t/2}-U^{t/2}\|_2^2.
$$
末步插入 $P$ 再用 $x^{t-2}(x-y)^2\lesssim(x^{t/2}-y^{t/2})^2$。同一比较也控制 $\|P-Q\|_*^2$，故 (12) 成立。对半正定测试阵 $R$，L08g (9) 还给
$$
                        k^{t-2}\|C-Q\|_t^t\lesssim\mathcal E . \tag{13}
$$

## 5. 负试探与真实主槽

还要控制 $D$ 的相位，(5) 只给 Gram 信息。以实 Hilbert–Schmidt 内积将
$$
 \sigma(D-Y)Q+(1-\sigma)(J_q(D)-J_q(Y))=X(C-Q)+(X-Y)Q
$$
与 $D-Y$ 配对，这是 (4) 减去 $YQ$。左边至少为 $(1-\sigma)b_Y(D)/q$。右边的绝对值至多
$$
 \|P^{1/2}(D-Y)\|_2\|P^{(K-1)/2}(C-Q)\|_2
   +\|(D-Y)Q^{1/2}\|_2\|(X-Y)Q^{1/2}\|_2
 \ \lesssim\ \sqrt{(b_Y(D)+\mathcal E)\mathcal E}.
$$
确实左侧权从 $Q$ 改成 $P$ 的平方差至多
$\|P-Q\|_t\|D-Y\|_q^2\lesssim \mathcal E+b_Y(D)$，这里用 L08g (3)、(11)；其余由 (11)、(12) 直接给出。故
$$
                  b_Y(D)+b_X(D^*)+K_Y(D^*)\lesssim\mathcal E .
 \tag{14}
$$
用到 $b_Y(D^*)=b_Y(D)$、$K_Y(D^*)\le c_0 b_Y(D^*)$。

截至此处，(3) 非负及 (11)–(14) 的最终估计只含连续项。在任意固定有限维以 $P+\varepsilon I,Q+\varepsilon I$ 近似，$C$ 不变，测试阵仍半正定。(4) 的唯一最优解连续，因严格凹且负的 $F(D)$ 项一致强制有界。锚规范可取酉群收敛子列，列数固定亦可固定锚列。于是上述界对原半正定点成立。这里逼近只证一个关于给定 $P,Q,C$ 的代数估计，不将逼近的 $R$ 当成真实包罚问题的对偶解。

回到原 $R$，由 (2)、(14)，将 (3) 中 $v$ 恢复到 $v_{\rm act}$ 至多损失 $O(k^2)\mathcal E$。又保留正列由 (11)、保留负列由 (14)、配平部分由 L13 (6) 第一式和 L13b (2) 如同 L13b (9)，有
$$
 \sum_{\rm all}|\rho_j|
   [\mathcal E+|z_j|K_X(N_j)+b_Y(N_j)]
                 \lesssim\mathcal E+\mathcal P_{\rm pair}.
$$
这里按分额平均，$G$ 组逐列交换行。故完全沿用 L13 (8)–(9) 的主槽配对估计，代价至多
$$
 C k^{1/t}\left[\mathcal E+\mathcal P_{\rm pair}
                +\sum_{\rm all}|\rho_j m_j| b_Y(D_j)\right],
$$
其中 $D_j$ 为真实主槽正半定形状，并非公共负试探 $D$。又 (11)–(13) 恢复全部双谱权，按 L08g §3、L08e (7)、L08j (2)，迹余差 $\Omega$ 在 $3\le t<4,\ t=4,\ t>4$ 的下界分别为 $-O(k^2)\mathcal E,\ 0,\ -O(k^{2/t})\mathcal E$。由于 $\rho_jm_j>0,\ |m_j|\gtrsim1/k$，真实主槽保留项控制上式中的主槽余差；纯轴项非负。取 $h$ 充分小，即有 $\Psi\ge0$，由 L13 §1 的带符号 Young 配对得 (1)。

**适用边界。** L13e 可在 $a=1$ 外容许小幅扰动，本稿不据此宣称跨越整个 $a<1$ 区域。使用 $M_0+n x^K\ell_x^{-1}$ 而不是孤立估计 $M_0^{-1}$ 是本证恢复无秩隙常数的必要步骤。
