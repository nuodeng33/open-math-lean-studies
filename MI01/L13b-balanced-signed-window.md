# L13b：等长近正交的原下界开窗，解除全部负梯度限制

**定理。** 存在 $\delta>0$，使 $8/5-\delta\le p\le8/5$ 时，对任意相容有限复矩形两行块阵 $T$，记 $C_{\rm orig}=C_p(T)$。若其两行非零，且
$$
   \left|\frac{\|(C_{\rm orig})_1\|_2}{\|(C_{\rm orig})_2\|_2}-1\right|\le\delta,\qquad
   \frac{\langle (C_{\rm orig})_1,(C_{\rm orig})_2\rangle}
        {\|(C_{\rm orig})_1\|_2\|(C_{\rm orig})_2\|_2}\le\delta,
$$
则
$$
                             \boxed{\ \|T\|_p\ge\|C_{\rm orig}\|_p\ } .
$$
行下标表示整条实标量行；两个 $\|\cdot\|_2$ 是欧氏范数。**不限制真梯度的符号、各组净质量、列数、最小正质量、纯轴列、各列斜率、块维数或秩。** 这从 [L13](L13-signed-near-orthogonal.md) 的有净质量条件窗口中移去该条件，但本稿只在靠近 $8/5$ 且两行长度接近的范围内。没有给出显式最大宽度。关键是把异组负槽按一张可实现的 Schur 乘子分配到正槽的伴随，恰好产生 [L13a](L13a-signed-allocation.md) 的谱对标量问题。经典证明，L13a 含整数证书，未 Lean，不主张首创。

## 1. 固定测试阵、配掉同组正负质量

令 $q=p/(p-1),\ K=2/(q-2),\ t=K+1,\ c_0=K/t=2/q,\ \nu=(t-2)/2$，于是 $K\le3$ 且充分靠近 $3$。取
$$
                    V=J_p(C_{\rm orig}),\qquad C_{\rm orig}=J_q(V).
$$
由 $VV^\top=(C_{\rm orig}C_{\rm orig}^\top)^{p-1}$，在原表行长接近且余弦小时，$V$ 亦有此性质，且余弦非负；这是二阶标量谱函数在归一单位阵附近的连续性，一致于所用的紧指数区间。若余弦等于零，用 L13 §1 即可。否则沿用该稿 §§1–2 所有约定：$a,d$ 是 $V$ 两行长度（最大值归一到一），
$$
 M=(VV^\top)^{1/K}=\begin{pmatrix}A&k\\ k&B\end{pmatrix},\quad
 H=(VV^\top)_{12}/k,\qquad
 R=\begin{pmatrix}A P&kC\\k C^*&B Q\end{pmatrix},\quad
 X=P^{K/2},\quad Y=Q^{K/2}.
$$
这里 $A,B$ 近一，$k>0$ 小，$H$ 近 $3$。$C$ 专指交叉测试块，不是原表。正形状固定，先在包罚目标中极小化负形状，再取该点的对偶测试阵 $R$；由 L13 (3)，**固定 $R$ 后只须使 $\Psi\ge0$，且在每个负形状上可对若干试探的 $\Psi$ 取加权平均作为下界**。确实真极大值不小于任何平均；(3) 在固定 $R$ 后按列相加，所以不同负列可用不同权重，既不复制真实输入也不改变 $M$。

混合列按 $|V_{1j}|\le|V_{2j}|$ 为 $E$，否则为 $G$。设
$$
       \rho_j=V_{1j}V_{2j}/(VV^\top)_{12},\qquad
       z_j=A V_{1j}/(k V_{2j}),\quad m_j=B V_{2j}/(k V_{1j})
$$
在 $E$ 定义，$G$ 则交换两行，含 $A,B$、$P,Q$、$X,Y$ 及 $C,C^*$；若交换全局行次序，原本等模的混合列仍归其原组（只用主槽不小于弱槽）。主形状 $D_j=Y+\Delta_j\succeq0$，弱形状 $N_j$。纯轴另计。$E$ 组的主式为
$$
 \mathcal B_j=z_j K_X(N_j)+L_E(N_j),\qquad
 L_E(N)=c_0(F(N)+F(Y))-2\operatorname{Re\,tr} C^* N Y,\qquad
 K_X(N)=F(X)/t+c_0 F(N)-\operatorname{tr}P NN^* ,
$$
$F(N)=\operatorname{tr}|N|^q$。$G$ 组记 $L_G$ 并作上述交换。由 L13 (8)，目标 $\Psi$ 是下列各项之和：
$$
 \begin{aligned}
 &\frac{\mathcal Q(C)}{H_0}
       -[\omega_X F(X)+\omega_Y F(Y)]/t+\sum_j\rho_j\mathcal B_j ,
       \qquad \Omega+\Psi_{\rm axis},\\
 &\sum_j\rho_j[m_j K_Y(D_j)+c_0 b_Y(D_j)
         -2\operatorname{Re\,tr}\Delta_j^*(C^* N_j-Y^{q-1})] .\tag{1}
 \end{aligned}
$$
沿用 [L08g](L08g-resolvent-orthogonal.md) §1 记号；尤其 $H_0=[A,B]x^K,\ \omega_X=A\partial_A H_0/H_0,\ \omega_Y=K-1-\omega_X$。$b_Y$ 表示 $F$ 的一阶余差。求和项按组交换。我们证明常数对 $K$ 从左趋于 $3$ 一致，详见 §5。

两组有符号质量都非负时直接用 L13，§5 说明那里的常数可取一致。故只须处理某组净负。交换行、组使
$$
             \sum_E\rho_j=1+n=p_0,\qquad \sum_G\rho_j=-n<0 .
$$
在各组先配掉等量的正负质量。每个被配掉的负质量上用试探 $N_E=J_p(CY)$ 或 $N_G=J_p(C^*X)$。如 L13 (4)，同组配平部分的主式贡献是正量
$$
    \mathcal P_{\rm pair}=
     \sum_{\rm paired,+}\rho_j[z_j K_X(N_j)+c_0 b_{N_E}(N_j)]
       +\sum_{\rm paired,-}|\rho_j z_j|K_X(N_E)\ \ge0 ,
       \tag{2}
$$
仍按组交换；下文出现部分质量时，$\rho_j$ 指对应的分额，$z_j,m_j$ 不变。保留部分为 $E$ 的正质量 $p_0$ 和 $G$ 的负质量 $n$。两种保留质量的谐预算仍成立，因 $\rho_j/z_j\ge0$。

## 2. 残余负槽的 Schur 试探

记 $E$ 中保留的 $\rho_j=p_0\pi_j$，$\pi_j>0,\ \sum\pi_j=1$。令
$$
 u_j=p_0 z_j,\quad a_0=A/B,\quad B_0=a^2/(BH),\quad
 v_{\rm act}=\sum_{\rm retained,\ G}|\rho_\ell z_\ell|.
$$
由 L13 §2 有
$$
 \sum_j\pi_j/u_j\le d^2/(p_0^2 A H),\qquad
             n\le B_0,\qquad n^2/B_0\le v_{\rm act}\le n .
$$
后两式用 $|z_\ell|\le1$ 及 Cauchy–Schwarz。$B_0$ 足够近 $1/3$，$d^2/(A H)$ 足够近 $1/3$。故 L13a 可用，参数为其中的 $a=a_0,\ B=B_0$，得 $\lambda_j$ 及 $c_j=p_0-n\lambda_j,\ v_j=\lambda_j n^2/B_0,\ r_j=\lambda_j(\omega_X+Kn)$，以及 $\theta_j,\Phi_j,g_j,d_j,J_j$。这里 $d_j(x,y)$ 是谱对分母，不是行长度。

在 $P,Q$ 的两谱基中写谱值 $x,y$、分量 $N_{xy}$（重谱按基向量计数）。定义
$$
       (\mathcal L N)_{xy}=\chi(x/y) N_{xy},\qquad
       \chi(x/y)=\frac{2\sqrt{xy}}{x+y}\frac{2xy}{x^2+y^2},
$$
一端或两端为零时取零。这一 Schur 乘子收缩所有 Schatten $q$ 范数。事实上 $2\sqrt{xy}/(x+y)$ 是函数 $\sqrt{2x}\exp(-x t')$ 与 $\sqrt{2y}\exp(-y t')$ 在 $L_2(0,\infty)$ 的内积，零谱取零函数；另一因子以 $x^2,y^2$ 代入。张量得到一组范数至多一的 Gram 向量。故 $\mathcal L N$ 是 $N\otimes I$ 在两组逐坐标收缩间的夹乘，算子范数收缩；伴随同理给迹范数收缩，再作 Schatten 插值。只需向量张成的有限维空间。更换行酉时，谱基同步变换，$\mathcal L$ 协变。

在每个保留的 $G$ 负槽上，按概率 $\pi_j\lambda_j$ 使用
$$
                            N_\ell=(\mathcal L N_j)^* .
$$
这些概率之和为一。由 §1，可直接计算平均后的 $\Psi$。在 (1) 主式中，$G$ 的 $K_Y$ 系数为 $v_{\rm act}$，以其下界 $n^2/B_0$ 替换只会减小目标。因此除去 (2)，主式至少为
$$
 \frac{\mathcal Q(C)}{H_0}-\frac{\omega_X F(X)+\omega_Y F(Y)}t+
 \sum_j\pi_j\left[
      u_j K_X(N_j)+p_0 L_E(N_j)
       +v_j K_Y((\mathcal L N_j)^*)-n\lambda_j L_G((\mathcal L N_j)^*)
                    \right].\tag{3}
$$
现在关键符号是 $v_j-n\lambda_j\le0$，故方括号中 $c_0(v_j-n\lambda_j)F(\mathcal L N_j)$ 可以从下以 $c_0(v_j-n\lambda_j)F(N_j)$ 代替。不对交叉项作绝对值估计。

## 3. 标量配方控制全部剩余形状

略去 $j$。展开 (3) 的方括号，用上述替换，得下界
$$
 \begin{aligned}
  &\frac{u-Kn\lambda}{t}F(X)+\frac{v+Kp_0}{t}F(Y)
     +c_0(c+u+v)F(N) \\
  &\qquad-\sum_{x,y}(u x+v y\chi^2)|N_{xy}|^2
          -2\operatorname{Re}\sum_{x,y}
                  \overline{C_{xy}}\, g(x/y)y^{K/2}N_{xy}.
 \end{aligned}\tag{4}
$$
这里来自 $G$ 的正交叉项为 $2n\lambda \operatorname{Re\,tr}C^*X \mathcal L N$，故 $g(w)=p_0-n\lambda\chi(w)w^{K/2}$。$y=0$ 时整个系数为零。置
$$
 \begin{aligned}
 I_N&=[\theta F(X)+(1-\theta)F(Y)]/t+c_0 F(N)
                     -\sum_{x,y}\Phi(x,y)|N_{xy}|^2\ge0,\\
 T_j'&=(c+u+v)I_N+
       \sum_{x,y} d(x,y)\left|N_{xy}
                -\frac{g(x/y)y^{K/2}}{d(x,y)}C_{xy}\right|^2 .
 \end{aligned}
$$
$I_N\ge0$ 为 L08g §2 的三线插值及 Young。双零谱对的加权项取零。配平方给 (4) 恰等于
$$
 T_j'+\frac{r-Kn\lambda}{t}F(X)
   +\frac{Kp_0-c-r}{t}F(Y)
       -\sum_{x,y}\frac{g(x/y)^2 y^K}{d(x,y)}|C_{xy}|^2 .
$$
按 $\pi$ 平均，两个常系数的分子分别为 $\omega_X,\omega_Y$，因为 $\sum\pi_j\lambda_j=1$。$L(x,y)/H_0=y^{K-1}H_{a_0}(x/y)$ 是 $\mathcal Q(C)/H_0$ 中的权。由 L13a (2)，(3) 因而至少为某固定正倍数的
$$
               \mathcal E_0:=\sum_j\pi_j T_j'+D_0,\qquad
               D_0=\|P^\nu C-C Q^\nu\|_2^2 .\tag{5}
$$
这里 $(x^\nu-y^\nu)^2\asymp(x-y)^2(x+y)^{K-3}$。

逐列有
$$
 u_j K_X(N_j)+K_Y(N_j^*)+
       \|(N_j-C Q^{(K-2)/2})Q^{1/2}\|_2^2\lesssim T_j'+D_0 .\tag{6}
$$
确实
$$
   (u-r)K_X(N)+(c+v+r)K_Y(N^*)=(c+u+v)I_N+\sum J|N_{xy}|^2 .
$$
把 $N_{xy}$ 按 $T_j'$ 中的平方拆开，套 L13a (2) 的 $J$ 估计即得；最后一项用 $y\lesssim d$ 及 $y^{K-1}(1-g y/d)^2$ 的估计。这正恢复 L08g (6) 所用的两种谱权，且不要求 $g$ 为正。

按 L13a，存在 $u_j\gtrsim1,\ T_j'\lesssim\mathcal E_0$ 的一列。以此列作 L08g §2 的同步锚规范，使其 $N_j\succeq0$，仍保持全部主槽半正定。$G$ 组试探按上行酉的逆右乘，故 (3)–(6) 保持。由 L08g (7)–(9) 的证明（只用 (6)、锚及 $R\succeq0$）得
$$
 \begin{aligned}
 &\|P^{t/2}-Q^{t/2}\|_2^2+\|C-Q\|_*^2+\|C-P\|_*^2
                        +k^{t-2}\|C-Q\|_t^t\lesssim\mathcal E_0,\\
 & b_Y(N_j)\lesssim T_j'+\mathcal E_0,\qquad
      \|D\|_*^2=\sum_{x,y}(x+y)^{t-2}|D_{xy}|^2 .
 \end{aligned}\tag{7}
$$
交换行后所需的第一行同样成立。

## 4. Schur 试探的相对误差和真实主槽

还需控制保留负槽的形状误差，而不只控制正列。我们证明
$$
              b_Y(\mathcal L N_j)+b_X((\mathcal L N_j)^*)
                              \lesssim T_j'+\mathcal E_0 .\tag{8}
$$
有 $0\le1-\chi(x/y)\lesssim (x-y)^2/(x+y)^2$，双零谱忽略。由 (6)、(7)，
$$
 \sum_{x,y} y(1-\chi)|N_{xy}|^2
 \ \lesssim\ \|(N-Y)Q^{1/2}\|_2^2
       +\sum_{x,y}y^t(1-\chi)|\langle e_x,f_y\rangle|^2
 \ \lesssim\ T_j'+\mathcal E_0 ,
$$
其中 $e_x,f_y$ 分别为 $P,Q$ 谱基；后一和本身由 $\|P^{t/2}-Q^{t/2}\|_2^2$ 控制。因 $F(\mathcal L N)\le F(N)$，
$$
 b_Y(\mathcal L N)-b_Y(N)
      \le q\operatorname{Re\,tr}Y^{q-1}(N-\mathcal L N).
$$
$Y^{q-1}=Q^{(K+2)/2}$，右侧由上面两项带 $1-\chi$ 的和作 Cauchy–Schwarz 控制，因 $(1+t)/2=(K+2)/2$。这证明首项。再用 $b_Y(D^*)=b_Y(D)$、$b_X(Y)\lesssim\mathcal E_0$ 及一阶余差准三角，得 (8)。故对保留的 $G$ 负列试探，其 $|z_\ell|K_Y((\mathcal L N_j)^*)$ 也由 (8) 控制，因 $|z_\ell|\le1$ 及 $K_Y(D)\le c_0 b_Y(D)$。

将各个试探的平均权记入对应的 $\rho$ 分额。由 (5)–(8) 以及 L13 (6)–(7) 对同组配平部分的证明，
$$
       \sum_{\rm all}|\rho_j|
            \big[\mathcal E_0+|z_j|K_X(N_j)+b_Y(N_j)\big]
                             \lesssim\mathcal E_0+\mathcal P_{\rm pair}.\tag{9}
$$
确切地，保留正列按 $p_0\pi_j$ 求和；保留负列的总质量 $n$ 按 $\pi_j\lambda_j$ 对试探平均，$\lambda_j$ 一致有界。配对部分按 (2) 的两项与 $b_Y(N_E)\lesssim\mathcal E_0$ 控制；后者是 L13 (6) 首式，用 (7) 和 $L_E(N_E)\le L_E(Y)$ 立即得到。式 (9) 左侧按所在组交换行，仅测量**真实正质量或明确带权的试探**。

现在还原 (1) 末行。因 $|m_j|\gtrsim1/k,\ \rho_j m_j>0,\ D_j\succeq0$，前两项合并控制
$\sum |\rho_j|\,|m_j| b_Y(D_j)$。最后一项由 L13 (9) 的逐列证明和此处 (7)、(9) 在绝对值下至多为常数乘
$$
 k^{1/t}\Big[\mathcal E_0+\mathcal P_{\rm pair}
                +\sum|\rho_j|\,|m_j| b_Y(D_j)\Big].
$$
用到 $|m_j z_j|=AB/k^2$，不要求试探的 $N_j$ 单位化。由 L08g §3 及 (7)，$\Omega\ge-O(k^2)\mathcal E_0$；$t=4$ 时直接由 [L08e](L08e-near-orthogonal-all-columns.md) (7) 的平方给 $\Omega\ge0$。故在小 $k$ 下
$$
          \Psi\gtrsim\mathcal E_0+\mathcal P_{\rm pair}+\Psi_{\rm axis}
                         +\sum|\rho_j|\,|m_j| b_Y(D_j)\ge0
$$
对平均试探成立，从而在 §1 真极大点成立。由 L13 §1 回代得到所求原下界。

## 5. 关于指数的一致性

说明所用常数可在 $K\le3$ 靠近 $3$ 的固定小区间内一致选取。L13a 已给出连续参数的统一余量。同组净质量均非负时 L13 调用的 L08f 本身也是一致的。L08g §§1–2、§4 和 L13 的其余代数、双谱基标量比较与幂权估计在该紧区间内一致：$q$ 离 $2,4$ 都有固定距离；$t$ 特别可限制在 $[7/2,4]$，$1/t$ 有固定正下界，$A,B$ 在正紧集。L08g §3 给 $\Omega$ 的估计有一个须单独核对的端点：

在 $t<4$ 时，L08g (11)–(16) 中每个积分都先带上 $d_t=\sin(\pi(t-3))/\pi$。其 (14) 第一式在 $\lambda>x+y$ 的积分常数以及 (15) 归一至大变量端的常数最多增长为 $O(1/(4-t))$；小变量端分别用有界性及 $\lambda^{t-3}$，一致可积。因此 $d_t$ 与上述积分常数之积一致有界。一次交换误差使用 (14) 两式各一半幂，仍只需一个 $d_t$。其 (16) 中二阶微分只在 $x+y=1,\ x/y\in[1/2,2]$ 上作，分母相对导数一致有界，至多增加幂级数指标的二次因子；几何级数的底数可固定，缩小 $k$ 即可。其余标量展开及切线相消在此紧指数区间无退化。故 $\Omega\ge-O(k^2)\mathcal E_0$ 的常数也可一致选取；$t=4$ 另用直接平方，不对发散积分取端值。

综上可以取单个 $\delta>0$ 同时限制三个窗口。无论应用同组配平还是异组 Schur 分摊，都使用原梯度的正负号，未假设正负组在同一侧，也没有在选择试探后改变 $R$。不涉及一般余弦、任意行长比或整个 $3/2<p<2$ 的结论。
