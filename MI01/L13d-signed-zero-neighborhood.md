# L13d：任意紧行比的近正交下界，跨组剩余负槽靠近原零块

**定理。** 固定 $3/2\le p<2,\ q=p/(p-1),\ K=2/(q-2),\ t=K+1,\ 0<\delta\le1$。对任意有限复矩形两行块阵 $T$，令
$$
 C_{\rm orig}=(\|T_{ij}\|_p),\qquad V=J_p(C_{\rm orig}),\qquad
 M=(VV^\top)^{1/K}=\begin{pmatrix}A&k\\k&B\end{pmatrix}.
$$
$J_p$ 在 SVD 中将奇异值换为 $p-1$ 次幂。设 $V$ 两行非零，行长比在 $[\delta,\delta^{-1}]$，行余弦 $h$ 充分小。存在仅依赖 $p,\delta$ 的 $\epsilon>0$，使在下述条件下
$$
                    \boxed{\ \|T\|_p\ge\|C_{\rm orig}\|_p\ } .
$$
$h=0$ 无附加条件。$h>0$ 时沿用 [L13](L13-signed-near-orthogonal.md) 分组：混合列 $V_{1j}V_{2j}\ne0$ 中 $|V_{1j}|\le|V_{2j}|$ 归 $E$，其余归 $G$。记
$$
 \rho_j=V_{1j}V_{2j}/(VV^\top)_{12},\qquad
 z_j=\begin{cases} A V_{1j}/(k V_{2j}),& j\in E,\\
                    B V_{2j}/(k V_{1j}),&j\in G .
       \end{cases}
$$
两个组的净质量 $\sum\rho_j$ 均非负时无附加条件；否则交换组和两行使 $G$ 的净质量为 $-n<0$。允许在 $G$ 的负质量中选出总量 $n$，即取
$0\le\gamma_\ell\le|\rho_\ell|$，$\sum\gamma_\ell=n$（只取 $G$ 的负列），要求
$$
                     \sum_\ell \gamma_\ell(1-|z_\ell|)\le\epsilon .
 \tag{1}
$$

**含义。** $C_{\rm orig}=MV$ 非负，故 $G$ 的负列有 $V_{1\ell}>0>V_{2\ell}$，$-1\le z_\ell<0$，且
$1-|z_\ell|=(C_{\rm orig})_{2\ell}/(k V_{1\ell})$。故只要剩余负质量能由原表弱块为零、或按此比例接近零的负列提供，就可允许任意大小的合法净负质量。尤其所有真负梯度槽都对应原零块时成立。亦允许任意多其他负列，只要能在本组内配掉。这里**不要求两行近等长**，不限制列数、块维数、秩、最小正质量及各射线间距。没有去掉 (1)；它与 [L13c](L13c-balanced-all-exponents.md) 的无符号条件近等长开窗互补。原表两行在任意固定正紧行长比且余弦充分小时，$VV^\top=(C_{\rm orig} C_{\rm orig}^\top)^{p-1}$ 也满足相应的行长比与小余弦条件，(1) 仍按真梯度判定。

关键技巧是**先分摊全部保留正槽，再把其均值送到一个不必收缩的乘子**。偏离原零块的唯一主项代价是 (1) 乘一个一阶余差。经典证明，未 Lean，不主张首创。

## 1. 一个介于两个相邻差商之间的严格 Pick 界

令 $G_\alpha(w)=(w^\alpha-1)/(w-1)$，在 $1$ 连续延拓。对 $0\le\sigma\le1$ 定义
$$
 g_\sigma(w)=G_K(w)+\sigma w^K,\qquad
 H_\sigma(w)=w+1/g_\sigma(w).
$$
则 $f_\sigma(s)=H_\sigma(s^{1/t})^t$ 在 $s>0$ 满足
$$
                   f_\sigma'(s)>1,\qquad f_\sigma''(s)<0.
 \tag{2}
$$

给出直接证明。对上半平面 $s$ 写 $w=s^{1/t},\ 0<\arg w=\theta<\pi/t$，主支。记
$A_0=G_K(w),\, B_0=G_t(w),\, D_0=G_{t+1}(w)$。有
$$
 H_\sigma=\frac{(1-\sigma)B_0+\sigma D_0}{(1-\sigma)A_0+\sigma B_0}.
$$
分母不为零，因为 $G_\alpha(w)=\alpha\int_0^1(1-v+vw)^{\alpha-1}dv$ 对 $\alpha=K,t$ 取值于角度 $[0,(t-1)\theta]$ 的小于半平面扇区。并且
$$
 \frac{B_0}{A_0}
    =\left[\frac Kt\int_0^1(1-v+v s)^{-1/t}dv\right]^{-1},
 \qquad
 \frac{D_0}{B_0}
    =\frac{t+1}t\int_0^1(1-v+v s)^{1/t}dv .
$$
两个比值的辐角都在 $(0,\theta)$，故 $\operatorname{Im}(B_0\overline{A_0}),\ \operatorname{Im}(D_0\overline{B_0}),\ \operatorname{Im}(D_0\overline{A_0})$ 均正，末项用 $2\theta<\pi$。展开分式即得 $\operatorname{Im}H_\sigma>0$。另一方面 $w g_\sigma(w)=B_0-1+\sigma s$ 虚部正，故 $H_\sigma/w=1+1/(w g_\sigma(w))$ 虚部负。于是
$0<\arg H_\sigma<\theta$，$f_\sigma$ 将上半平面映入上半平面。负实轴的上侧边值仍有严格不等式：两个积分的被积函数在过零两侧分别取扇区的两条边，两段都有正长度，奇点可积；也可直接按原函数在两端求值。$B_0$ 在这里仍有正虚部。

为明示严格性，在割平面上对 $(f_\sigma(s)-1-s)/s$ 用 Cauchy 公式。由 $H_\sigma-1=w^K(1-\sigma+\sigma w)/g_\sigma$，零端 $f_\sigma-1=O(|s|^{K/t})$；无穷端 $f_\sigma-s=O(|s|^{1/t})$，由 $g_\sigma$ 的首项（固定 $\sigma$）即得。故小、大圆弧贡献消失，合并两岸得
$$
 f_\sigma(s)=1+s+\frac1\pi\int_0^\infty
        \frac{s}{s+r}\frac{\operatorname{Im}f_\sigma(-r+i0)}r\,dr \qquad(s>0).
$$
两端估计也容许在正轴局部微分两次，严格正密度即给 (2)。

## 2. 从切点到全部保留正列

沿用 L13 §§1–2 的归一化和测试顺序。先固定正槽形状、极小化负槽的包罚目标，再在该点固定对偶阵
$$
 R=\begin{pmatrix}A P&k C\\ k C^*&B Q\end{pmatrix}\succeq0,\qquad
 X=P^{K/2},\quad Y=Q^{K/2},\quad H=(VV^\top)_{12}/k .
$$
$C$ 为交叉测试块。有限维下极小点存在且是固定 $R$ 后 $\Psi$ 的真极大点，故负槽可以另选。$h=0$ 或两组净质量均非负时用 [L08j](L08j-all-orthogonal.md) 的带符号推论；同理只须处理 $n\ge n_*>0$，因为充分小的 $n$ 已由该推论处理，$n_*$ 可固定为只依赖 $p,\delta$ 的正数。

在同组内配平正负，保留 $E$ 中正质量 $p_0=1+n$ 和 $G$ 中的负质量 $\gamma_\ell$。被配掉的负质量使用 L13b (2) 的无罚交叉最优试探。质量切分仅对固定 $R$ 的试探作平均，不改变实际块结构。置
$$
 \rho_j=p_0\pi_j\quad (E\text{ 保留}),\quad
 \sum_j\pi_j=1,\quad a=A/B,\quad G=G_K(a),\quad
 \omega=a G_K'(a)/G,\quad \sigma=nG/a^K .
$$
行长比有界，$a$ 在固定正紧集上，$A,B,H\asymp1,\ k\asymp h$。由 L13 §2 的谐预算、$|z_\ell|\le1$ 和 L08g §1 的小 $k$ 展开，
$$
 n\le \|V_1\|_2^2/(BH)=a^K/G+O(k^2),\qquad
 \sum_j\pi_j/z_j\le\|V_2\|_2^2/(p_0 A H)
          \le(1+O(k^2))/(a G p_0).
 \tag{3}
$$
因此 $\sigma$ 可略超 $1$，下文用紧性吸收而不对它直接调用 (2)。

设 $Z=a g_\sigma(a)=aG p_0,\ R_*=(\omega+Kn)/p_0=a g_\sigma'(a)/g_\sigma(a)$。对 $0\le\sigma\le1$，将 (2) 在 $s=a^t$ 作切线，代 $s=(aw)^t$，乘 $g_\sigma(a)^t$，得
$$
 \left(Z w+\frac{g_\sigma(a)}{g_\sigma(aw)}\right)^t
       \le (1+Z)^{t-1}[(Z-R_*)w^t+1+R_*].
$$
切线斜率严格大于极限斜率，故
$(1+Z)^{t-1}(Z-R_*)>Z^t$。不等式在 $w=1$ 相切、二阶差严格正，其余 $w\ge0$ 严格。于是 [L08h](L08h-harmonic-splitting.md) §3 的谐分裂可在 $1/Z$ 略增以容纳 (3) 后使用。具体地，设
$$
 \theta_j=(z_j-r_j)/(1+z_j),\quad
 \Phi_j(x,y)=(\theta_j x^t+(1-\theta_j)y^t)^{1/t},\quad
 d_j=(1+z_j)\Phi_j-z_j x,\quad J_j=d_j+r_j x-(1+r_j)y.
$$
由 L08h (6)，可选
$$
 \sum\pi_j r_j=R_*,\quad 1+r_j\gtrsim1,\quad |r_j|\lesssim1,\quad
 z_j-r_j\gtrsim z_j,\quad d_j\gtrsim x+y,
$$
并且 $w=x/y$ 时
$$
 \frac{g_\sigma(aw)}{g_\sigma(a)}
       -\sum_j\frac{\pi_j}{d_j(w,1)}
       \gtrsim (w-1)^2(1+w)^{K-3}.
 \tag{4}
$$
确实在单个切点的 $1/Z$ 发生小变动后，$d(w,1)$ 在 $1$ 的值及导数仍为 $1,-R_*$，斜率余量保持。在 $w=1$ 用相切后的二阶差，$0$ 端用严格差，$+\infty$ 端用 $d(w,1)\gtrsim w$ 和 $g_\sigma(aw)\gtrsim w^{K-1}$，其余用紧性。上述界在 $a$ 的正紧集、$\sigma\in[0,1]$ 上一致，故也容许 (3) 给出的 $\sigma$ 超出 $1$ 的 $O(k^2)$ 扰动；无穷端下界仍然成立。$d_j\gtrsim x+y$ 在这里对全部列成立，因为只分裂单组且始终有正的 $D_0$ 下界（L08h 末段）。再由同处的二阶导估计及幂平均，
$$
             0\le J_j\lesssim \Delta^2 d_j,\qquad
             \Delta=\frac{|x-y|}{x+y}.
 \tag{5}
$$

## 3. 负槽乘子和逐谱对的鞍点

沿用 L13b (1)–(3) 的 $F,\ K_X,\ L_E,\ L_G$ 和主式记号，$c_0=K/t$。在 $P,Q$ 两谱基上写谱值 $x,y$，同向分量记下标 $xy$。置
$$
  L(x,y)=y^{K-1}G_K(aw)/G,\qquad
  \widetilde L=L+n x^K/y,\qquad
  \bar N=\sum_j\pi_j N_j ,
$$
其中 $N_j$ 是保留的正弱槽形状。只在 $x+y>0$ 使用以下比值，单轴取极限，双零加权项置零。选**同一个**试探 $N_\ell=D^*$ 给每份保留负质量，令
$$
     D_{xy}=\ell(w)\bar N_{xy},\qquad
     \ell(w)=\frac{p_0 x^{K/2}y^{K/2}}{y L+n x^K}
             =\frac{p_0 G w^{K/2}}{g_\sigma(aw)} .
 \tag{6}
$$
$\ell(1)=1$，两端取零，双零亦取零。此处不要求该乘子收缩，后面只证它有界并控制其一阶余差。

先把保留负列的 $v_{\rm act}=\sum_\ell\gamma_\ell |z_\ell|$ 暂时换成 $n$，准确改变量留到末节。这时除配平部分以外的主式为
$$
 \mathcal E_*=\sum_{x,y}L|C_{xy}|^2
 -[\omega F(X)+(K-1-\omega)F(Y)]/t
 +p_0\sum_j\pi_j[z_j K_X(N_j)+L_E(N_j)]
 +n[K_Y(D^*)-L_G(D^*)].
$$
负槽的 $F(D)$ 恰好相消。令
$$
 I_j=[\theta_j F(X)+(1-\theta_j)F(Y)]/t+c_0 F(N_j)
                        -\sum_{x,y}\Phi_j|N_{j,xy}|^2\ge0
$$
为 L08g §2 的三线插值余差。提出 $p_0\sum\pi_j(1+z_j)I_j$ 后，两个常数项为零，因为
$p_0R_*-Kn=\omega,\ p_0(K-1-R_*)+n=K-1-\omega$。
对单个谱对略去下标，剩下
$$
 \begin{aligned}
 L|C|^2-2p_0 y^{K/2}\operatorname{Re}\bar C\bar N
    +2n x^{K/2}\operatorname{Re}\bar C D-ny|D|^2
          +p_0\sum_j\pi_j d_j|N_j|^2.
 \end{aligned}
$$
这里 $\bar C$ 仅表示复共轭，$\bar N$ 仍指均值。设
$$
   \Gamma=\frac{p_0 y^{K/2}}{\widetilde L},\qquad
   \Lambda=\sum_j\pi_j/d_j,\qquad e_j=1/(\Lambda d_j).
$$
代入 (6) 后，上式**恒等于**
$$
  L|C-\Gamma\bar N|^2+
       p_0\sum_j\pi_j d_j|N_j-e_j\bar N|^2+
       \frac{p_0}{\Lambda}\left(1-\frac{p_0 y^K\Lambda}{\widetilde L}\right)|\bar N|^2.
 \tag{7}
$$
确实 $D=(x^{K/2}/y)\Gamma\bar N$，交叉项系数为 $-2L\Gamma$，配平方总代价为 $-\widetilde L\Gamma^2|\bar N|^2$。$y=0<x$ 时 $\Gamma,D$ 都取零，括号取一；$x=0<y$ 直接代入即可。

由 (4)，
$$
  1-\frac{p_0 y^K\Lambda}{\widetilde L}
    =1-\frac{g_\sigma(a)\sum_j\pi_j/d_j(w,1)}{g_\sigma(aw)}
    \gtrsim \Delta^2 .
$$
在 $w$ 有界时直接用 (4)；在 $w$ 大时第二项为 $O(w^{-K})$，不可仅拿 (4) 除以可能为 $w^K$ 量级的 $g_\sigma(aw)$ 来推无穷端。故 (7) 三项及所有 $I_j$ 都非负。以下把各谱对的 (7) 记为 $B_{xy}$；有 $\sum B_{xy}\le\mathcal E_*$。

## 4. 恢复锚定与乘子误差

首先有 $\Delta^2\sum\pi_j d_j |N_j|^2\lesssim B_{xy}$，由 (7) 及 $\sum\pi_j d_j e_j^2=1/\Lambda$。套 (5) 并用恒等式
$$
 (z_j-r_j)K_X(N_j)+(1+r_j)K_Y(N_j^*)
       =(1+z_j)I_j+\sum_{x,y}J_j|N_{j,xy}|^2
$$
即得 $\sum\pi_j[z_j K_X(N_j)+K_Y(N_j^*)]\lesssim\mathcal E_*$。进一步，
$$
 \|P^\nu C-C Q^\nu\|_2^2
 +\sum_j\pi_j\|(N_j-C Q^{(K-2)/2})Q^{1/2}\|_2^2
         \lesssim\mathcal E_*,\qquad \nu=(K-1)/2 .
 \tag{8}
$$
说明：$L\asymp(x+y)^{K-1}$，$L\Gamma^2\lesssim y\lesssim1/\Lambda$，故
$\Delta^2 L|C|^2\lesssim B_{xy}$，给第一项。第二项先用 (7) 第一项把 $C$ 换成 $\Gamma\bar N$，因为 $y^{K-1}\lesssim L$；再用第二项把 $N_j$ 换成 $e_j\bar N$，因为 $y\lesssim d_j$。余下只须
$$
 \sum_j\pi_j y|e_j-\Gamma y^{(K-2)/2}|^2\lesssim\Delta^2/\Lambda.
$$
在 $x/y$ 靠近 $1$ 时，$d_j(w,1)=1+O(\Delta)$ 一致于 $j$，由 (5) 和 $r_j$ 有界；$\Gamma y^{(K-2)/2}=p_0G/g_\sigma(aw)=1+O(\Delta)$。其余区域用 $\sum\pi_j y e_j^2\lesssim1/\Lambda$ 及 $p_0G/g_\sigma(aw)$ 有界。故 (8) 成立。双零项均无贡献。

(3) 使 $z_j\gtrsim1$ 的一批列质量有正下界，故可取其中一列使上述平均控制的三个非负列量之和为 $O(\mathcal E_*)$。如 L08g §2 对此列用上行酉及 $G$ 组输入逆酉，把这列的 $N_j$ 变成正半定。各谱基同步变换，所以 $\bar N,D$ 的变换也完全相容。由 L08g (3)、(7)–(9) 的相同证明，
$$
 \begin{aligned}
 &\|P^{t/2}-Q^{t/2}\|_2^2+\|C-Q\|_*^2+\|C-P\|_*^2
                  +k^{t-2}\|C-Q\|_t^t\lesssim\mathcal E_*,\\
 &b_X(Y)+\sum_j\pi_j [z_j K_X(N_j)+b_Y(N_j)]\lesssim\mathcal E_* .
 \end{aligned}\tag{9}
$$
其中 $\|D'\|_*^2=\sum_{x,y}(x+y)^{K-1}|D'_{xy}|^2$。具体地，锚列的两项 $K$ 先给 $P,Q$ 的谱幂差；(8) 的右权再给 $(C-Q)Q^\nu$，交换子恢复 $P^\nu(C-Q)$，正半定性给 $k^{t-2}$ 项。对每列 $b_Y(N_j)$ 只需 $K_Y(N_j^*)$ 与 $\|(N_j-Y)Q^{1/2}\|_2^2$，故用平均形式的 (8) 足够。

**非收缩乘子。** 我们证明
$$
                  b_Y(D)+b_X(D^*)\lesssim\mathcal E_* .
 \tag{10}
$$
先记一个无维数估计。任意在 $[0,\infty]$ 上总变差有界的实函数 $f$，在正谱行列上乘 $f(x/y)$ 的 Schatten $q$ 算子范数由端值和总变差控制。确实对阈值 $x/y\le r$，按 $x$ 将行排序、按 $y$ 将列排序，保留各列的嵌套行前缀。若输入为 $Z$、结果为 $W$，则 $i\le j$ 时 $(W^*W)_{ij}=(W^*Z)_{ij}$，故
$$
      \|W\|_4^4\le2\|W^* Z\|_2^2\le2\|W\|_4^2\|Z\|_4^2 .
$$
在 $2$ 处显然收缩，插值即得 $2\le q\le4$ 所需界；严格阈值同理。用阈值积分或有限谱值分段求和即得一般结论。零谱行列可以分别以正交投影切出，任一单零或双零矩形上的常数乘子也有此界。

函数
$$
                 \ell(w),\qquad
                 j(w)=\frac{\ell(w)-1}{w^{K/2}-1}
$$
均有统一有界的总变差：$w=1$ 可去，参数在紧集上且 $n\ge n_*>0$，在 $0,\infty$ 分别有 $\ell=O(w^{K/2}),O(w^{-K/2})$，对数导算子 $w\partial_w$ 作用后仍有同阶界（直接微分 (6)）。$j-1$ 在零端及 $j$ 在无穷端也满足相应阶与导数阶。记两乘子为 $\mathcal L,\mathcal J$，双零处令二者为零。按双谱基
$$
               D-Y=\mathcal L(\bar N-Y)+\mathcal J(X-Y).
$$
由 [L08c](L08c-two-cluster-lift.md) (2)、(9) 及凸性，$F(\bar N-Y)+F(X-Y)\lesssim\mathcal E_*$，故 $F(D-Y)\lesssim\mathcal E_*$。对 $\bar N-Y$ 和 $X-Y$ 的右 $Q^{1/2}$ 权由 (9) 直接控制；左 $P^{1/2}$ 权也可控，因为改左权的平方差至多
$\|P-Q\|_t\|D'\|_q^2$，其中 $D'$ 为相应增量，且 $\|P-Q\|_t^t\lesssim\mathcal E_*$。这两种权与双谱基乘子相容，故同样控制 $D-Y$，再把左权改回 $Q^{1/2}$。由 L08c (2) 得 $b_Y(D)\lesssim\mathcal E_*$。用 $b_Y(D^*)=b_Y(D)$ 和 $b_X(Y)$ 的上界得 (10)。

## 5. 回代真实负系数

恢复实际 $v_{\rm act}$ 后，主式恰为
$$
 \mathcal E_*-(n-v_{\rm act})K_Y(D^*)+\mathcal P_{\rm pair},
$$
其中 $\mathcal P_{\rm pair}\ge0$ 是 L13b (2) 的配平余量。因 $K_Y(D^*)\le c_0 b_Y(D^*)$，由 (10)、(1) 先取 $\epsilon$ 充分小，使主式至少为 $\mathcal E_*/2+\mathcal P_{\rm pair}$。再由 (9)、(10) 和 $|z_\ell|\le1$，所有保留试探的
$\sum|\rho_j|[|z_j|K_X(N_j)+b_Y(N_j)]$ 按组交换后均为 $O(\mathcal E_*)$；配平部分与 L13b (9) 同理，由 L13 (6) 首式及 $\mathcal P_{\rm pair}$ 控制。于是 L13 (9) 的真实主槽配对误差仍为相对 $O(k^{1/t})$，且 L13b (1) 末行的前两项仍控制主槽加权余差。由 (9) 第一行及 L08g §3、L08e (7)、L08j (2)，迹余差 $\Omega$ 在 $3\le t<4,\ t=4,\ t>4$ 三种情形的下界分别为
$-O(k^2)\mathcal E_*,\ 0,\ -O(k^{2/t})\mathcal E_*$。取 $h$ 充分小，主槽与迹余差都可吸收。固定测试阵的真极大点不劣于所用平均试探，按 L13 §1 回代即为原下界。证毕。

**未闭合处。** 当净负组剩余量和 (1) 的原弱块缺口都离零，乘子虽有界却非收缩，(10) 只有依赖行比和指数的常数；不能由此断言任意缺口可吸收。上面的 Pick 证明和谐预算分摊都不需要有限数值枚举。
