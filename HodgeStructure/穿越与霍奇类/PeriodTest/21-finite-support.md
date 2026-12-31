# 一般光滑射影簇上的有限极点与实际支撑

本稿是新手证，须独立查错。它不用法函数的平坦芽、单值分层、奇异退化或一份低维霍奇猜想。方法是在极化线丛的穿孔总空间作有限次下降。只构造足以检出原来绝对类的那份带支撑 de Rham 类，不要求相对提升本身始终平坦。

## 1　结论

$X$ 为任意固定的光滑连通复射影簇，$\dim X=M=2n$，$h=c_1(H)$ 为很丰沛极化，$S_a=H^0(X,H^a)$，$K_a=H^0(X,K_X\otimes H^a)$。$Y=V(F)$ 为光滑 $d$ 次截面，$U=X\setminus Y$。取
$$
                   e\in H^M(X,Y;\mathbb C)=H_c^M(U;\mathbb C)
$$
并记其绝对像为 $\lambda$。假设 $\lambda$ 是有理 $(n,n)$ 类，不要求 $e$ 本身满足霍奇或有理条件。对 $k\ge1$ 取泛函
$$
                 \mu_k(P)=(k-1)!\int_e P/F^k,\qquad P\in K_{kd}.
$$

在 $X$ 上选 $c$ 份同次 $\gamma\ge1$ 的截面 $Q_i$，设它们的概形交 $W$ 为余维 $c$ 的完全交，$1\le c<M$，记 $r=M-c\ge n$。厚化和奇点均允许，也不要求 $Y$ 横截 $W$。令 $J=(Q_i)\subset S$。只要
$$
                 d>(M+1)\gamma+C_X,                                \tag{1}
$$
其中 $C_X$ 仅依赖 $(X,H)$，则有如下单阶充分条件
$$
   \boxed{\quad\mu_{r+2}(Q_i K_{(r+2)d-\gamma})=0\ (\forall i)
                  \quad\Longrightarrow\quad
                     \lambda|_{X\setminus W}=0 .\quad}            \tag{2}
$$
若 $e\in F^n$，允许更宽的输入。令 $r=n+l$，$0\le l<n$。只需
$$
       \mu_k(J^{k-n})=0\qquad(n+1\le k\le n+l+2).                    \tag{3}
$$
这里消失指每份生成元乘积再乘全部补足 $K_{kd}$ 的扭转顶形式后取值为零。(2) 对全部较低阶的传递只用补乘 $F$。对于 (3)，$k\le n$ 部分的 $\mu_k$ 本来就为零，因 $P/F^k$ 所在滤过至少是 $F^{n+1}$。在 $l=1$ 时只用三个连续阶数 $n+1,n+2,n+3$，而 (2) 只用第 $n+3$ 阶。支撑维数若至多 $n+1$，非零有理 $(n,n)$ 目标 $\lambda$ 由支撑解消上的常数和除子推前，因而确实代数。

## 2　穿孔线丛和两种微分

令 $\pi:E=(H^{-d})^\times\to X$，局部线坐标记作 $t$，径向 Euler 场为 $R=t\partial_t$，正权一函数为 $f=tF$。记
$$
        V_k^p=(\pi_*\Omega_E^p)_k,\qquad \theta=df\wedge .
$$
$V_k^p$ 有自然短正合列
$$
  0\to\Omega_X^p(kd)\to V_k^p
            \xrightarrow{\ \iota_R\ }\Omega_X^{p-1}(kd)\to0,
                   \quad V_k^{M+1}=K_X(kd).
$$
收缩后把线坐标权理解为扭转。$d_E$ 不改权，$\theta$ 把权升一，二者平方零且反对易。权零处 $\iota_R$ 把 $d_E$ 送到 $-d_X$。不要求这些正合列分裂。

设 $D_-=d_E-\theta$，作用于全部正权的有限直和。对纯权 $k>0$ 定义
$$
          \mathcal I_k(\omega)=(k-1)!\,f^{-k}\iota_R\omega\big|_U .
$$
结果水平、权零，下降到 $U$ 的普通 $(p-1)$ 形式。由 Cartan 公式
$$
         \mathcal I(D_-\omega)=-d_X\mathcal I(\omega),\qquad
                  \mathcal I_1(\theta\pi^*\alpha)=\alpha|_U.         \tag{4}
$$
这两条等式足够，不用声称某种未验证的指数积分比较定理。特别，$\mu_k$ 是作用于 $H^0(X,V_k^{M+1})$ 的泛函，它在任何从 $H^0(X,V_k^M)$ 来的 $D_-$ 边界上为零。

按 [Serre 对偶](https://stacks.math.columbia.edu/tag/0AU3)，仍记相应的类为 $\mu_k\in H^M(X,V_{-k}^0)$。$\iota_R$ 收缩的外积给 $V_{-k}^p$ 与 $V_k^{M+1-p}$ 的完美层配对，值在 $K_X$。于是
$$
          d_E\mu_k+\theta\mu_{k+1}=0\quad\text{在 }H^M(X,V_{-k}^1).
                                                                    \tag{5}
$$
这里 $d_E$ 对 Čech 上同调的作用按复向量空间层理解。验证符号时，只需用 $\iota_R d_E=-d_X\iota_R$ 在权零成立，且 $\operatorname{tr}_X d_X$ 在 $H^M(X,\Omega_X^{M-1})$ 上为零。这也可由光滑射影簇 Hodge–de Rham 退化或积分 Stokes 定理得到。直接对 $\mu_k$ 与正权 $M$ 形式 $\beta$ 的乘积微分，给出 $d_E$ 项的负号，$\theta$ 项不带该负号，故配对 $D_-$ 的对偶关系恰为 (5)。

## 3　必须控制的有限份厚化

置
$$
 C_a=\mathcal E xt_X^c(\mathcal O_X/\mathcal J^{a+1},\mathcal O_X)
              =0:_{\mathcal H_W^c(\mathcal O_X)}\mathcal J^{a+1}
                     \quad(0\le a\le r+1),
$$
其中 $\mathcal J$ 是 $W$ 的理想层。等式可用正则列的 Koszul 解消与 $\mathcal J^a/\mathcal J^{a+1}$ 在 $W$ 上局部自由逐层得到。$C_a$ 的分层块为 $\mathcal O_W((c+b)\gamma)$ 的若干份，$0\le b\le a$。在局部上同调上 $d_E$ 把 $C_a$ 送到 $C_{a+1}$，因微分 $\mathcal J^{a+2}$ 的任一乘积只会损失一份因子。$\theta$ 保持层。

只需以下两个有限消失断言。
$$
     H^i(X,C_a\otimes V_{-k}^p)=0
                 \quad(i<r,\ k\ge1,\ a\le r+1),                    \tag{6}
$$
$$
     H^r(X,C_a\otimes V_{-k}^p)\longrightarrow H^M(X,V_{-k}^p)
                        \quad\text{单射}.                          \tag{7}
$$
第一式由各分层块、$V_{-k}^p$ 的正合列与 $W$ 的 Koszul 解消得到。全都在 $X$ 上用负扭转的 Serre 对偶消失即可，因为最不负的扭转次数不超过 $(c+r+1)\gamma-d=(M+1)\gamma-d$。第二式是带支撑忘却的有限层，其 Serre 对偶是
$$
 H^0(X,V_k^{M+1-p})\longrightarrow
               H^0(X,V_k^{M+1-p}\otimes\mathcal O_X/\mathcal J^{a+1}).
$$
它由 $H^1(X,V_k^{M+1-p}\otimes\mathcal J^{a+1})=0$ 满射。该幂次完全交理想层有长度 $c-1$ 的线性型解消，扭转从 $-(a+1)\gamma$ 到 $-(a+c)\gamma$。也可不用幂次解消，按各短正合列
$$
    0\to\mathcal J^{b+1}\to\mathcal J^b\to
              \operatorname{Sym}^b(\mathcal O_W(-\gamma)^c)\to0
$$
归纳。每一层的全局截面都可先在 $X$ 上提升其系数，再乘 $Q$ 的相应单项式。系数提升只需 $\mathcal J$ 的普通 Koszul 解消给出的消失。因而 (7) 成立。这个直接证明还给出，$H^0(K_X(kd)\mathcal J^{a+1})$ 由 $Q$ 的 $(a+1)$ 次乘积乘补足顶形式张成。例如可先将 $\mathcal O_X^c(-\gamma)\otimes\mathcal J^a\to\mathcal J^{a+1}$ 的核由 Koszul 关系逐层解消，或使用下一节第 1 项的局部自由幂次解消。

## 4　从顶次下降到权零的带支撑类

在 (2) 情形可取 $C_0$ 容纳每个 $\mu_k$，在 (3) 情形取 $C_{k-n-1}$ 容纳 $\mu_k$，负下标一律为零。具体地，(7) 对于 $p=0$ 的像是所有消去 $H^0(K_X(kd)\mathcal J^{a+1})$ 的顶次泛函。故由条件同时得到所需原像。更宽松也可把两种情形统一放入 $C_{k-1}$。对手证的这一步，幂次解消可直接如下核实。

1. 在 $c$ 个形式变量的多项式环上，$\mathfrak m^{a+1}$ 由全体 $a+1$ 次单项式按字典序逐个添加。每个新元在旧理想中的冒号由一组变量生成，将某个末位变量换成一个更早变量即可验证。第一个元单独处理，其余冒号至多 $c-1$ 个变量。故用这些 Koszul 复形的映射锥得到长度至多 $c-1$、第 $j$ 项只含次数 $a+1+j$ 的自由解消。用 $Q_i$ 代入后仍正合。在 $W$ 上局部，由正则列，$\operatorname{Tor}_{>0}$ 对剩余域消失，再用 $\mathfrak m$ 各次幂商的有限滤过得到对所有幂次商的消失。在 $W$ 外至少有一个 $Q_i$ 可逆，解消已局部分裂。逐次代入和齐次扭转给出上一节的层解消。
2. 取有限仿射开覆盖，在 $C_{k-1}\otimes V_{-k}^0$ 的 Čech 次数 $r$ 选余闭代表 $\xi_{k,0}$，$1\le k\le r+2$。依次构造
$$
   \xi_{k,p}\in\check C^{r-p}(C_{k+p-1}\otimes V_{-k}^p),\qquad
          p\le r,\quad k\ge1,\quad k+p\le r+2,
$$
满足
$$
          \check\delta\,\xi_{k,p}
                   =d_E\xi_{k,p-1}+\theta\xi_{k+1,p-1}.             \tag{8}
$$
第一步右侧在第 $r$ 次上同调为零，用 (7) 及 (5)。忘支撑与 $d_E,\theta$ 相容，可直接在局部化 Čech 代表上计算；虽然有限层随 $d_E$ 增一，它们到局部上同调的包含仍使图交换。以后右侧由反对易自动余闭，(6) 使其有原像。到最后 $d_E\xi_{1,r}+\theta\xi_{2,r}$ 是零次 Čech 余闭，因 $r\ge1$，仍由 (6) 为零。
3. 定义 $\alpha_p=\theta\xi_{1,p-1}$，$1\le p\le r+1$，系数在 $\mathcal H_W^c(V_0^p)$，Čech 次数 $r+1-p$。则 $\check\delta\alpha_1=0$，$\check\delta\alpha_p=-d_E\alpha_{p-1}$，且 $d_E\alpha_{r+1}=0$。最后一项使用刚才的零次余闭。按总复形符号调整各项，即得权零总次数 $M+1$ 的带支撑类。这里把局部上同调列加回了 $c$。因 $W$ 为完全交，局部上同调只有第 $c$ 行，计算确实给带支撑超上同调。径向收缩给一份
$$
                         \zeta\in H_W^M(X,\mathbb C).
$$

## 5　只用有限复形比较原类

先在负权侧记 $N$ 为 $V_{-k}^p,\ k\ge1,\ k+p\le r+2$ 的有限复形，微分为 $D_+=d_E+\theta$，越出边界的项舍去。它是自然商复形，因为 $d_E$ 使 $k+p$ 升一，$\theta$ 保持，权零随后单列。将权零 $V_0^p$ 也纳入，保留 $p\le r+2$，得短正合列中的中间复形。连接映射从 $N$ 到权零的移位就是对 $k=1$ 使用 $\theta$。同一短正合列可在有支撑和无支撑上同调中使用。各处都取通常的 Čech 与复形次数的 Koszul 总化符号，(8) 的写法通过按 $p$ 逐项乘固定符号转成总化余闭式。

第 4 节造出的 $\xi$ 是 $N$ 的一份带支撑总次数 $M$ 类。其连接类就是 $\alpha$ 在截至 $r+2$ 次的商复形里的投影。第 4 节最后一步又证明了 $\alpha$ 是完整复形中的带支撑类。这一步独立于只做截断比较。经忘支撑后，$\xi$ 的各个 $p=0$ 读数依 (7) 恰为 $\mu_k$。局部上同调只有第 $c$ 行，忘支撑与连接交换可由计算有支撑群的 Čech 映射锥和逐项截断核对。

取 $a\in F^cH^M(X,\mathbb C)$，由形式次数至少为 $c$ 的总余闭元表示。正权侧只需有限子复形 $P$，各项为
$$
             V_k^p,\qquad k\ge1,\quad p-k\ge c,\qquad
                            D_-=d_E-\theta .
$$
确实 $d_E$ 升高 $p-k$，$\theta$ 保持。$\theta\pi^*a$ 在此子复形给出总次数 $M+1$ 的类，因为 $\theta^2=0$，且 $\theta$ 与 $d_E$ 反对易。$P$ 与负权商 $N$ 有自然配对，取同一 $k$ 的相反权外积，其余为零。被 $N$ 截掉的 $k+p_->r+2$ 项与 $P$ 相乘时，若能配权则
$$
                    p_-+p_+>r+2+c=M+2,
$$
已超过 $\dim E=M+1$。因此截断不损坏配对。外积后施以 $\iota_R$ 与 $X$ 的 de Rham 顶次迹。配对确实下降到超上同调，因为 $D_+$ 与 $D_-$ 的 $\theta$ 项在乘积的 Leibniz 式中抵消，权零上 $\iota_R d_E=-d_X\iota_R$，而全微分取迹为零。对各 Čech 交叠用通常带 Koszul 符号的杯积即可。

$P$ 的每个层都由 Serre 消失无正次上同调，因 $k>0$。所以 $\theta\pi^*a$ 的类可在同一个有限子复形中由一批全局顶形式 $\beta_k\in H^0(X,V_k^{M+1})$ 表示。把 (4) 作用到该子复形，得
$$
                  \sum_k[\mathcal I_k(\beta_k)]=a|_U
$$
差统一的移位符号。由 $\xi$ 的顶次读数，配对为
$$
       \langle\xi,\theta\pi^*a\rangle
              =\pm\sum_k\mu_k(\beta_k)=\pm\int_e a|_U
              =\pm\int_X\lambda\,a .
$$
这里左侧 $\xi$ 先忘支撑，$\beta_k$ 用收缩同构识别作 $K_{kd}$。因为 $\beta_k$ 已是顶形式，负权侧只有 $p_-=0$ 参与。另一方面将 $\theta$ 移到 $\xi$ 一侧，只用 $k=1$ 的读数，得到恰好是 $\alpha$ 径向收缩的像与 $a$ 配对。权零形式次数 $>r+2$ 不影响此配对。全部符号由 $M$ 和总化约定固定，与 $a$ 无关。

因此 $\zeta$ 忘支撑后的像与 $\lambda$ 同 $F^cH^M(X)$ 的配对相等，差统一符号。由于 $c\le n$，这包含全部 $(n,n)$ 测试。带支撑上同调到光滑射影 $X$ 的像是有理霍奇子结构，取 $(n,n)$ 分量仍属于像，故 $\lambda$ 本身在像内。由有理线性消元取回有理原像，证毕。这里没有声称任意非霍奇目标也能恢复全部分量。

## 6　证据边界

核心是带支撑局部上同调的有限下降与径向收缩。基础资料可对照 [Hartshorne 的代数 de Rham 上同调](https://pmihes.centre-mersenne.org/item/10.1007/BF02684298.pdf)和 [Grothendieck 对偶的迹与相容性](https://stacks.math.columbia.edu/tag/0B6X)。在非横截 $Y$ 上没有使用奇异边界的弱 Lefschetz。这里未证明每份原类都存在满足小秩要求的提升。
