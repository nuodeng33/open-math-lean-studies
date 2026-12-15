# L13：近正交的原下界，允许两组中任意多负梯度槽

**定理。** 固定 $3/2\le p\le8/5,\ q=p/(p-1)\in[8/3,3]$，$0<\delta\le1$。令 $T$ 为任意有限复矩形两行块阵，$C_{\rm orig}=C_p(T)$ 为其块范数表，$V=J_p(C_{\rm orig})$ 为真梯度，即奇异值换成 $p-1$ 次幂，零不变。假设 $V$ 的两行均非零、欧氏长度比在 $[\delta,\delta^{-1}]$，行夹角余弦为 $h$。删去全零列；把 $|V_{1j}|\le|V_{2j}|$ 的列归 $E$，其余归 $G$。存在仅依赖 $q,\delta$ 的 $\epsilon_*,\eta_*>0$，满足：若 $h\le\epsilon_*$，且 $h>0$ 时
$$
             \boxed{\quad
   \sum_{j\in E}V_{1j}V_{2j}\ \ge-\eta_* (VV^\top)_{12},\qquad
   \sum_{j\in G}V_{1j}V_{2j}\ \ge-\eta_* (VV^\top)_{12},
                       \quad}\tag{1}
$$
则
$$
                          \|T\|_p\ge\|C_{\rm orig}\|_p .
$$

这是原低指数的同一表比较，不是仅有非负定权上界的对偶。每组内部允许任意条负梯度列；负槽可以恰对应原表的零块，且可以分居两行。特别**两个组的带符号总质量均非负**时即可，不要求每列非负。还允许一组净质量小幅为负，但未证明任意大的组间失衡。全程无块维数、列数、单列最小质量或秩的条件。

方法：在负梯度槽使用有惩罚的双对偶；选定迹幂测试以后，负槽可重新选择。各组内先精确消掉等量的正负贡献，再只对**剩余正质量**用 [L08g](L08g-resolvent-orthogonal.md) 的分摊。小幅跨组失衡之所以可处理，是因为两组各自最优主项在公共形状处不仅常数相同，一阶项也相同。负槽惩罚这个基本思路见 Davis 的 [Signed](https://itsdavis.com/solved-conjectures/results/audenaert-norm-compression/signed/)，本证明不调用其比较结论。下文沿用 [L08e](L08e-near-orthogonal-all-columns.md)、[L08f](L08f-continuous-allocation.md)、L08g 的先决结果；经典证明，含 L08f 的有限代数检验，未 Lean，不主张首创。

## 1. 负槽变分和固定测试阵

有 $VV^\top=(C_{\rm orig}C_{\rm orig}^\top)^{p-1}$，故 $(VV^\top)_{12}\ge0$（二阶实谱差商）。$h=0$ 时原表两行不共用非零列，逐行用正阵 Schatten $p/2$ 拟范数反三角不等式即可。以下取 $h>0$ 充分小。归一化两行长度 $a,d\in[\delta,1]$，置
$$
 K=2/(q-2),\quad t=K+1\in[3,4],\quad c=K/t=2/q,\quad \nu=(t-2)/2,\qquad
 M=(VV^\top)^{1/K}=\begin{pmatrix}A&k\\ k&B\end{pmatrix},\qquad
 H=(VV^\top)_{12}/k .
$$
由 L08g §1，$A,B,H\asymp1$，$k\asymp h$。有 $C_{\rm orig}=J_q(V)=MV\ge0$ 逐项。每列至少一正槽；若 $V_{1j}<0$，则 $0<-V_{1j}\le(k/A)V_{2j}$，故该列属 $E$；负下槽同理必在 $G$。每条纯轴列的非零槽也必为正。

记 $F(N)=\operatorname{tr}|N|^q,\ w_{ij}=V_{ij}(C_{\rm orig})_{ij}$，记正、负槽为 $I_+,I_-$，零槽忽略。将所有块补到同一有限方阶。正槽取单位 Schatten $q$ 对偶支撑 $W_{ij}$，使 $\operatorname{Re\,tr}W_{ij}^*T_{ij}=(C_{\rm orig})_{ij}$。负槽的形状 $W_{ij}$ 可任意，置 $U_{ij}=V_{ij}W_{ij}$。只须证明
$$
      \min_{(W_{ij})_{I_-}}
      \Big[F(U)+\sum_{I_-}|w_{ij}|F(W_{ij})\Big]\le\sum_{I_+}w_{ij}F(W_{ij}).
       \tag{2}
$$
确实由负槽 Hölder 及 $q(1-x)\ge1-x^q$（$x\ge0$），在 (2) 的极小点
$$
 \begin{aligned}
 (q-1)\|T\|_p^p
    &\ge q\operatorname{Re\,tr}U^*T-F(U)\\
    &\ge (q-1)\sum_{ij} w_{ij}=(q-1)\|C_{\rm orig}\|_p^p .
 \end{aligned}
$$
负槽不要求形状范数不超过一。若 $w_{ij}=0$ 但 $V_{ij}<0$，(2) 仍对其变分：$F(U)$ 单独使全部负槽变量强制有界，极小点存在。

固定一个极小点 $U_*$ 和 $R=(U_*U_*^*)^{1/K}$。对任意形状，定义
$$
       \Psi=\frac{\operatorname{tr}R^t/t+c\sum w_{ij}F(W_{ij})
                            -\operatorname{tr}R UU^*}{k^2 H} .\tag{3}
$$
在极小点，$k^2H\Psi=c(\sum w_{ij}F(W_{ij})-F(U_*))$。重要的是，**固定此 $R$ 后，$\Psi$ 在负槽变量上凹，且上述极小点是其极大点**。确实负权乘凸函数、负的正二次型都凹，而 $D(c F(U_*))[\dot U]=2\operatorname{Re\,tr}\dot U^* R U_*$ 与二次项的导数相同；故导数为零。这也处理奇异 $R$。因此为证 (2)，可在保持 $R$ 和所有正形状不变的前提下，另选负形状使 $\Psi\ge0$。不交换未经证明的极大极小。

## 2. 只向标量分摊交付剩余正质量

下文 $C$ 专指测试阵的交叉块：
$$
 R=\begin{pmatrix}A P&k C\\k C^*&B Q\end{pmatrix}\succeq0,\qquad
 X=P^{K/2},\quad Y=Q^{K/2}.
$$
采用 L08g §1 的 $H_0,\omega_X,\omega_Y,\mathcal Q,\Omega,\Psi_{\rm axis},K_X,b_Y$；尤其
$$
 K_X(N)=t^{-1}F(X)+c F(N)-\operatorname{tr}P NN^*,\qquad
 b_Y(N)=F(N)-F(Y)-DF_Y[N-Y].
$$
$t=4$ 时相同记号由 L08e 给出，$H_0=A^2+AB+B^2$。在混合列置
$$
 \rho_j=\frac{V_{1j}V_{2j}}{(VV^\top)_{12}},\qquad
 z_j=\frac{A V_{1j}}{k V_{2j}},\quad m_j=\frac{B V_{2j}}{k V_{1j}}
                                          \quad(j\in E).
$$
对 $G$ 组**始终交换两行**，包括 $A,B$、$P,Q$、$X,Y$、$C,C^*$。此后逐列公式写 $E$ 的版本，$G$ 用交换版本。主槽 $D_j=Y+\Delta_j$ 经独立右酉取半正定，弱槽记 $N_j$；如有负槽它必是弱槽。纯轴仅活跃形状取半正定。使用同步酉变换，正槽配对不变。混合列有
$$
 \sum_j \rho_j=1,\quad \rho_j/z_j>0,\quad
 \operatorname{sgn}\rho_j=\operatorname{sgn}m_j=\operatorname{sgn}z_j,\quad
 |m_j|\gtrsim1/k,\quad m_j z_j=AB/k^2,\qquad -1\le z_j<0\ \text{在负列}.
$$
尤其
$$
 \sum_E \rho_j/z_j\le d^2/(AH),\qquad
 \sum_G \rho_j/z_j\le a^2/(BH),\qquad \sum_j|\rho_j|\lesssim1 ,
$$
末步因负列 $|z_j|\le1$，负质量先由前两式控制。纯轴的 $\rho_j=0$，不参与上述比值求和。

令 $\mu_E=\sum_E \rho_j$，$s_E=\min(1,\max(0,\mu_E))$，$s_G=1-s_E$。在每组内从正列的 $\rho_j$ 中留下 $\widehat\rho_j\in[0,\rho_j]$，使和为 $s_E,s_G$；负列令 $\widehat\rho_j=0$。此选择可行，因为每组正质量至少为本组有符号质量及零的较大值。于是
$$
 \sum\widehat\rho_j=1,\qquad
 \sum_{j\in E}\frac{\widehat\rho_j}{z_j}\le\frac{d^2}{A H},\qquad
 \sum_{j\in G}\frac{\widehat\rho_j}{z_j}\le\frac{a^2}{B H}.
$$
保留的列均有正 $z_j$。故按 L08g §1 的同一标量尺度比较，可以将 $(\widehat\rho_j,z_j)$ 的正支撑交给 L08f。**不再使用被抵消的正质量作分摊。**

## 3. 同组最优弱槽和两组首阶抵消

置
$$
 L_E(N)=c(F(N)+F(Y))-2\operatorname{Re\,tr}C^* N Y,\qquad
 N_E=J_p(CY),\qquad L_E^*=L_E(N_E).
$$
则 $L_E(N)-L_E^*=c\,b_{N_E}(N)\ge0$，因 $J_q(N_E)=CY$。同样 $N_G=J_p(C^* X)$。在每组的负形状上取该组的 $N_E$ 或 $N_G$。令
$$
 \mathcal E_0=\frac{\mathcal Q(C)}{H_0}
   -\frac{\omega_X F(X)+\omega_Y F(Y)}t+
   \sum_j\widehat\rho_j[z_j K_X(N_j)+L_E(N_j)] ,
$$
最后一项按组交换。其余同样以 $\mathcal E$ 表示将 $\widehat\rho_j$ 换回有符号 $\rho_j$ 的结果。逐项收集得**恒等式**
$$
 \begin{aligned}
 \mathcal E={}&\mathcal E_0+
 \sum_{\rho_j>0}(\rho_j-\widehat\rho_j)
    [z_j K_X(N_j)+c\,b_{N_E}(N_j)]\\
  &+\sum_{\rho_j<0}|\rho_j z_j|K_X(N_E)
                   +(\mu_E-s_E)(L_E^*-L_G^*) .\tag{4}
 \end{aligned}
$$
两项求和同样按组交换。前两行中除最后一项外全部非负。这里 $\rho_j z_j>0$ 在负列仍成立，而不是将 $\rho_j$ 直接取绝对值。

将 L08g §2、§3 仅用于 $\mathcal E_0$。其证明中 (6)–(10) 只需所留正质量的分摊条件、$\sum\widehat\rho_j=1$ 及 $R\succeq0$；$\Omega$ 与主槽误差尚未合并，不需要剩余列本身实现整个标量表。具体地选一条 $\widehat\rho_j>0$ 的锚列作 L08g §2 的同步酉规范，交换行时连同组名对调。$N_E,N_G$ 随相同的左右酉协变，故 (4) 不变。得
$$
 \begin{aligned}
 &\mathcal E_0\ge0,\qquad \Omega\ge-O(k^2)\mathcal E_0,\qquad
 \mathcal D=\|P^{t/2}-Q^{t/2}\|_2^2\lesssim\mathcal E_0,\\
 &\|C-Q\|_*^2+\|C-P\|_*^2+k^{t-2}\|C-Q\|_t^t\lesssim\mathcal E_0,\\
 &\sum_j\widehat\rho_j[z_j K_X(N_j)+b_Y(N_j)]\lesssim\mathcal E_0 .
 \end{aligned}\tag{5}
$$
这里 $\|D\|_*^2=\sum_{x,y}(x+y)^{t-2}|D_{xy}|^2$ 用 $P,Q$ 的两谱基，亦即与 $\|P^\nu D\|_2^2+\|D Q^\nu\|_2^2$ 可比。$t=4$ 时用 L08e (8)–(11) 给前两种谱权及 $\Omega\ge0$，L08g (9) 从正半定性推出的证明在 $t=4$ 原样适用，给出同样的 $k^2\|C-Q\|_4^4$ 界。所有按组交换版本也成立。

现在证明
$$
 b_Y(N_E)+L_E(Y)-L_E^*\lesssim \mathcal E_0,\qquad
                         |L_E^*-L_G^*|\lesssim\mathcal E_0 .\tag{6}
$$
由最优性和 $QY=Y^{q-1}$，
$$
 0\le L_E(Y)-L_E^*
   =2\operatorname{Re\,tr}(C-Q)^*(N_E-Y)Y-c\,b_Y(N_E).
$$
使用 $Y=Q^\nu Q^{1/2}$，该配对的绝对值至多
$\|(C-Q)Q^\nu\|_2\,\|(N_E-Y)Q^{1/2}\|_2\lesssim\sqrt{\mathcal E_0 b_Y(N_E)}$，
其中必须用 $b_Y$ 的右侧 Gram 权。故首式成立，另一组同理。此外
$$
 \tfrac12(L_E(Y)-L_G(X))
 =\frac Kt\operatorname{tr}(Q^t-P^t)
        -\operatorname{Re\,tr}C^*(Q^K-P^K).
$$
把 $C$ 换成 $Q$ 后，右侧为 $-\operatorname{tr}(Q^t/t+K P^t/t-QP^K)$，按双谱基比较其绝对值为 $O(\mathcal D)$。换回时的误差由 Cauchy–Schwarz 至多
$$
 \|C-Q\|_*
 \left[\sum_{x,y}\frac{(x^K-y^K)^2}{(x+y)^{t-2}}
                            |\langle e_x,f_y\rangle|^2\right]^{1/2}
              \lesssim\|C-Q\|_*\sqrt{\mathcal D}\lesssim\mathcal E_0 ,
$$
双零项取零，因为 $K=t-1$。这给 (6) 的末式。若只分别估计 $F(X),F(Y)$，就无法在任意接近取等时控制组间失衡。

## 4. 带符号的主槽恢复

由 (1) 有 $|\mu_E-s_E|\le\eta_*$。先取 $\eta_*$ 足够小，使 (4) 的最后一项绝对值至多 $\mathcal E_0/2$。故 $\mathcal E$ 控制 $\mathcal E_0$ 以及 (4) 全部非负附加项。对各混合列置
$$
       V_j'=\mathcal E_0+|z_j|K_X(N_j)+b_Y(N_j),\qquad
            \sum_j|\rho_j|V_j'\lesssim\mathcal E .\tag{7}
$$
验证求和式：$K_X$ 项由 (4)、(5)；保留正质量的 $b_Y$ 由 (5)，负质量的由 (6)。其余已配掉正质量的 $b_Y$ 用
$b_Y(N_j)\lesssim b_{N_E}(N_j)+b_Y(N_E)$，
即 [L08c](L08c-two-cluster-lift.md) 式 (2) 的余差准三角，接 (4)、(6) 和 $\sum|\rho_j|\lesssim1$。无任何质量比下限。

现在恢复主槽。L08g (5) 展开是纯代数，使用有符号 $\rho_j,z_j,m_j$ 仍原样成立：
$$
 \begin{aligned}
 \Psi={}&\mathcal E+\Omega+\Psi_{\rm axis}\\
 &+\sum_j\rho_j
    [m_j K_Y(D_j)+c\,b_Y(D_j)
          -2\operatorname{Re\,tr}\Delta_j^*(C^*N_j-Y^{q-1})] .\tag{8}
 \end{aligned}
$$
主槽 $D_j\succeq0$，故 $K_Y(D_j)\gtrsim b_Y(D_j)$。又 $|m_j|\gtrsim1/k$，$\rho_j m_j>0$，故即使 $\rho_j<0$，上式前两个求和项合并仍控制 $|\rho_j|M_j'$，其中 $M_j'=|m_j|b_Y(D_j)$。

完整列的误差满足
$$
        |\operatorname{tr}\Delta_j^*(C^*N_j-Y^{q-1})|
                         \lesssim k^{1/t}(V_j'+M_j').\tag{9}
$$
具体地在 L08g §4 的证明中只换用 $|z_j|,|m_j|$ 作正权。所需输入全部由 (5)、(7) 给出：$K_Y(N_j^*)\le c\,b_Y(N_j^*)=c\,b_Y(N_j)$。为核对幂次，令 $N_j=N_0 U'$，$N_0=(N_jN_j^*)^{1/2}$，$U'$ 补齐为酉。将
$$
 C^*N_j-Y^{q-1}=Q(N_j-Y)+(C^*-Q)(N_0-X)U'+(C^*-Q)XU'
$$
逐一配 $\Delta_j$。第一项由 $b_Y$ 两侧 Gram 权得系数 $O(|m_j|^{-1/2})$。第二项用 $t,q,q$ Hölder，系数
$O(k^{-(t-2)/t}|m_j z_j|^{-1/q})=O(k^{1/t})$。第三项用 $X=P^\nu P^{1/2}$，$\|P^\nu(C-Q)\|_2^2\lesssim\mathcal E_0$，及 L08g (3) 的两谱基比较
$$
 \|U'^*P U'-Q\|_t^t\lesssim K_X(N_j)+K_Y(N_j^*)
                         \lesssim(1+1/|z_j|)V_j' .
$$
故 $\|P^{1/2}U'\Delta_j^*\|_2^2$ 至多为常数乘
$[|m_j|^{-1}+(1+1/|z_j|)^{1/t}|m_j|^{-2/q}](V_j'+M_j')$，
系数为 $O(k^{(t-1)/t})$，因为 $|m_j z_j|=AB/k^2$。这给 (9)，包含 $t=3,4$。

最后将 (9) 乘 $|\rho_j|$ 求和，由 (5)、(7)、(8) 取 $k$ 充分小，得
$$
 \Psi\gtrsim \mathcal E+\Psi_{\rm axis}+\sum_j |\rho_j| M_j'\ge0.
$$
按 §1 的极值顺序回代即证 (2)，定理得证。

## 5. 覆盖和限制

例如取
$$
            V=\begin{pmatrix}1&1&\epsilon\\
                               -\epsilon/8&\epsilon&\sqrt2\end{pmatrix},
            \qquad C_{\rm orig}=J_q(V).
$$
当 $\epsilon\downarrow0$，行尺度比趋一，余弦趋零，且
$k/B=(7/8+\sqrt2)\epsilon/(2K)+o(\epsilon)>\epsilon/8$，
故 $C_{\rm orig}$ 对充分小正 $\epsilon$ 逐项正，$J_p(C_{\rm orig})=V$。两组有符号质量均为正，而真梯度恰有两条异斜率正列和一条严格负槽列。这里对该压缩表的**所有实际矩形块输入**给比较，不只是对其张量实现，也不需要把两条正列预先取成同一射线。

反之若 $\mu_E<-\eta_*$ 或 $\mu_G<-\eta_*$，(6) 只给相对有界而非充分小的余项，本文不能由 (4) 保证吸收。条件 (1) 始终按真梯度而不是 $C_{\rm orig}$ 来判定；总有符号质量为一并不保证各组均非负。
