# L13i：以净负槽的实际二阶预算分摊正斜率

**结论。** 沿用 [L13f](L13f-net-negative-shorter-row.md)、[L13g](L13g-transposed-saddle-harmonic.md)。固定 $3/2\le p<2,\ q=p/(p-1),\ K=2/(q-2),\ t=K+1$ 和 $0<\delta\le1$。存在只依赖 $p,\delta$ 的 $h_*,\varepsilon>0$，使下述条件给出两行任意有限多列复矩形块表的原下界
$$
                  \|T\|_p\ge\|C_{\rm orig}\|_p,
       \qquad C_{\rm orig}=(\|T_{ij}\|_p).
$$
令 $V=J_p(C_{\rm orig})$ 是真梯度，要求两行非零、欧氏长度比在 $[\delta,\delta^{-1}]$，行余弦 $h\le h_*$。$h=0$ 或两组净质量都非负时无附加条件；其余情形按 L13f 换行使 $G$ 组净负 $-n$，写
$$
 M=(VV^\top)^{1/K}=\begin{pmatrix}A&k\\k&B\end{pmatrix},
 \quad a=A/B,\qquad
 G_K(a)=\frac{a^K-1}{a-1},\quad
 L=aG_K(a),\quad R=a^K/G_K(a),\quad p_0=1+n.
$$
$G_K(1)=K$。$a\ge1$ 已有 L13f；以下只讨论 $0<a<1$。混合列参数 $\rho_j=V_{1j}V_{2j}/(VV^\top)_{12}$；$|V_{1j}|\le|V_{2j}|$ 时属 $E$，$z_j=A V_{1j}/(kV_{2j})$，否则属 $G$ 并交换两行定义 $z_j$。

在各组内部配平正负，允许按质量分额切开。设保留 $E$ 组正质量 $\mu_j$，$\sum\mu_j=p_0$，保留 $G$ 组负质量的绝对值 $\gamma_\ell$，$\sum\gamma_\ell=n$；各自不超过对应原质量的绝对值。只要求**有一种**这样的保留使下列判据成立。定义
$$
 v_{\rm act}=\sum_\ell\gamma_\ell |z_\ell|,\quad
 s=v_{\rm act}/n,\quad r=R s,\quad
 d_j=1-L/z_j,\qquad b_j=\min((d_j)_+,r/(1+r)).
$$

**判据。** 定义
$$
 \mathcal B=\max\left\{\sum_{d_j>0}\alpha_j\mu_j b_j:
       0\le\alpha_j\le1,\quad
       \sum_{d_j>0}\alpha_j\mu_j d_j\le\sum_{\rm all}\mu_j d_j\right\}.
 \tag{1}
$$
右侧的 all 只指保留的正列。若约束不可行，置 $\mathcal B=0$。要求
$$
                       n-\mathcal B\le\varepsilon .
 \tag{2}
$$
这是一个标量分配，不需枚举分组。按 $b_j/d_j$ 从大到小用满预算即可：在两项之间把相同的 $d$ 质量从低比值换到高比值不减目标；可分割，最后一项可取分额。固定保留方式后，(1) 只用一遍排序。

**直接推论。** 若所有保留正列均有
$$
                  z_j\le L(1+r),
 \tag{3}
$$
就成立；特别不要求 $z_j$ 有正下界。更一般，只要
$$
         \sum_j\mu_j\big(1/(1+r)-L/z_j\big)_+\le\varepsilon/2
 \tag{4}
$$
也成立。事实上 L13f (2) 给 $\sum\mu_j L/z_j\le1+O(k^2)$，故总预算 $\sum\mu_j d_j\ge n-O(k^2)$。预算非负时，可从 $d_j>0$ 的列恰取这一预算，(4) 控制截去的总量；预算为负时 $n=O(k^2)$。改小 $h_*$ 即可。(3) 同 [L13g](L13g-transposed-saddle-harmonic.md) 要求每个 $z_j$ 不低于约 $L(1+n)$ 的方向**相反**；本稿允许若干很小的斜率、高低并存，以及 (1) 允许的长尾。在 $v_{\rm act}=n^2/R$ 的紧预算极限有 $r=n$，不能由本稿自动覆盖所有分散。以下为经典证明，未 Lean，不主张首创。

## 1. 同核的虚拟主式

沿用 L13f 的包罚和取极值顺序。先固定正槽，极小化负槽包罚，再固定相应的半正定测试阵；在此固定测试阵后，真实负试探是极大点，故可另选试探给下界。各组内部被配掉部分按 [L13b](L13b-balanced-signed-window.md) (2) 保留非负余量；以下只写剩余主式。使用 L13f 的 $P,Q\succeq0,\ X=P^{K/2},\ Y=Q^{K/2}$、交叉测试块 $C$，及保留正列的弱槽形状 $N_j$。写
$$
 \begin{aligned}
 &F(N)=\operatorname{tr}|N|^q,\quad c=K/t,\qquad
 K_X(N)=F(X)/t+c F(N)-\operatorname{tr}P NN^*,\\
 &L_E(N)=c(F(N)+F(Y))-2\operatorname{Re\,tr}C^*NY,\quad
 L_G(D^*)=c(F(D)+F(X))-2\operatorname{Re\,tr}D^* X C,\\
 &\omega=aG_K'(a)/G_K(a),\qquad
 \ell(x,y)=y^{K-1} G_K(ax/y)/G_K(a),\\
 &J=\sum_{x,y}\ell(x,y)|C_{xy}|^2
          -[\omega F(X)+(K-1-\omega)F(Y)]/t,\quad
 B_j=z_jK_X(N_j)+L_E(N_j).
 \end{aligned}
$$
$x,y$ 是 $P,Q$ 双谱基的谱值，端点取连续值。所有保留负槽用同一个试探 $D^*$，则目标主式是
$$
 \mathcal E=J+\sum\mu_j B_j+n[s K_Y(D^*)-L_G(D^*)].
 \tag{5}
$$
这里的 $s$ 用**真实的** $v_{\rm act}/n$，不先替换成 $n/R$。由 [L13d](L13d-signed-zero-neighborhood.md)，只须考虑 $n-v_{\rm act}$ 大于固定正数的情形。L13f (2) 给 $v_{\rm act}\ge n^2/R-O(k^2)$，故此后可设 $n$ 离零、$s\in[c_*,1-c_*]$，$c_*>0$ 依赖 $p,\delta$。$a,L,R$ 均在固定正紧集。

取 $D=D_s$ 极大化 $s K_Y(D^*)-L_G(D^*)$。其可变部分为
$$
  2\operatorname{Re\,tr}D^*XC-s\operatorname{tr}D QD^*-(1-s)c F(D);
$$
严格凹且强制，其唯一极大点满足 $sD Q+(1-s)J_q(D)=X C$。**每个虚拟单列组都用同一个 $s$**，所以可共用这一极大点。

取 (1) 的解，必要时将 $\alpha_j$ 同比缩小，使
$$
 m=\sum_{d_j>0}\alpha_j\mu_j b_j=\min(n,\mathcal B),
 \qquad 0\le\Delta:=n-m\le\varepsilon .
$$
前面已令 $n$ 离零，故此时 (1) 必可行。$d_j\le0$ 的 $\alpha_j$ 取零。对 $\alpha_j>0$，写
$$
 n_j=\frac{b_j}{1-b_j}=\min(z_j/L-1,r),\qquad
 w_j=\frac{\alpha_j\mu_j}{1+n_j},\qquad
 \mathcal E_j=J+(1+n_j) B_j+n_j[s K_Y(D_s^*)-L_G(D_s^*)].
$$
其余正份额合成一个**无负组**，总权 $w_0=\sum_j (1-\alpha_j)\mu_j$；$w_0>0$ 时写
$$
 \mathcal E_0=J+\sum_j\frac{(1-\alpha_j)\mu_j}{w_0} B_j .
$$
由 (1) 有 $\sum(1-\alpha_j)\mu_j L/z_j\le w_0$，即该组满足纯 $E$ 的谐预算。由分配直接相加，
$$
 \begin{aligned}
 &\sum_j w_j n_j=m,\qquad w_0+\sum_j w_j=1+\Delta,\\
 &E=w_0\mathcal E_0+\sum_j w_j\mathcal E_j,\qquad
 \boxed{\quad\mathcal E=E-\Delta[J+L_G(D_s^*)]+\Delta s K_Y(D_s^*).\quad}
 \end{aligned}\tag{6}
$$
$w_0=0$ 时省略对应项。与 [L08n](L08n-common-negative-disintegration.md) 的变行比分配不同，**核 $J$ 在所有组内原样不变**，故无 $K-2$ 核扰动；这里只消耗净负二阶预算相对于正斜率的余量。

## 2. 各虚拟组的统一余量

记 $b_Y(N)$ 为 $F$ 的一阶余差，用 [L08n](L08n-common-negative-disintegration.md) 的
$$
 \|B\|_*^2=\sum_{x,y}(x+y)^{K-1}|B_{xy}|^2,\qquad
 \mathcal D=\|P^{t/2}-Q^{t/2}\|_2^2+\|C-Q\|_*^2+\|C-P\|_*^2 .
$$
各组可分别选酉规范，使
$$
 \mathcal D+b_Y(D_s)+b_X(D_s^*)+K_Y(D_s^*)
       +\sum_{\rm group}\pi_{j|\rm group}[z_j K_X(N_j)+b_Y(N_j)]
           \ \lesssim\ \mathcal E_{\rm group}.
 \tag{7}
$$
$\pi$ 是无负组的条件概率或单列组的一点概率。常数只依赖 $p,\delta$，不依赖列数、组数、$n_j$ 的正下界和单组质量。

先说明任何给定规范下，都有
$$
             b_Y(D_s)+b_X(D_s^*)+K_Y(D_s^*)\lesssim\mathcal D .
 \tag{8}
$$
这是 L13f §5 的同一配对：将 $s(D_s-Y)Q+(1-s)(J_q(D_s)-J_q(Y))=X(C-Q)+(X-Y)Q$ 与 $D_s-Y$ 配对。左边至少 $(1-s)b_Y(D_s)/q$，右边至多
$C_1\sqrt{(\mathcal D+b_Y(D_s))\mathcal D}$，用 $P$ 改 $Q$ 权的损失至多 $\|P-Q\|_t\|D_s-Y\|_q^2$，再用 [L08g](L08g-resolvent-orthogonal.md) (3) 和 [L08c](L08c-two-cluster-lift.md) (2) 的准三角。因 $1-s$ 离零即得 (8)。本式不要求 $s=n_j/R$。

* 无负组：L08g (4)、(6)–(8) 配合 [L08h](L08h-harmonic-splitting.md) 的实参数分裂即给 $\mathcal D$ 和正列项；见 [L08j](L08j-all-orthogonal.md)。这些是主式估计，未用半正定测试阵的 $k^{t-2}$ 项。再用 (8)。
* 单列组，$n_j$ 离零：有 $0<n_j/R\le s\le1-c_*$ 和 $z_j\ge L(1+n_j)$。因 $K_Y\ge0$，**在同一给定 $P,Q,C,N_j$ 下**
$$
 \mathcal E_j
 \ge \max_D\{J+(1+n_j)B_j+n_j[(n_j/R)K_Y(D^*)-L_G(D^*)]\}.
$$
右侧由 L13g (6)–(9) 的单列转置主式估计，给某规范的 $\mathcal D+z_jK_X(N_j)+b_Y(N_j)$。若 $z_j>L(1+n_j)$，多余部分直接保留。再在该规范用 (8) 控制真正试探 $D_s$，**不**把它与右侧的极大点认作同一个。
* 单列组，$n_j$ 很小：由 $z_j\ge L$，先用无负组给 $\mathcal D+z_jK_X(N_j)+b_Y(N_j)\lesssim J+B_j$ 的规范。在该规范中，
$$
 B_j-L_G(D_s^*)\ge -O(\mathcal D).
$$
事实上 $L_E(N_j)-L_E(Y)\ge-O(\mathcal D)$ 由 [L13](L13-signed-near-orthogonal.md) (6)；$|L_E(Y)-L_G(X)|\lesssim\mathcal D$ 也是该稿的双谱抵消。另有
$$
 |L_G(D_s^*)-L_G(X)|\le c\,b_X(D_s^*)+
       2\|P^{(K-1)/2}(C-P)\|_2\,\|P^{1/2}(D_s-X)\|_2
       \lesssim\mathcal D
$$
由 (8) 与 $b_X(D_s^*)$ 的右权；$X=P^{(K-1)/2}P^{1/2}$。由此在 $\mathcal E_j$ 中吸收 $O(n_j)\mathcal D$，再用 (8)。先按这一证明固定小 $n_j$ 的门槛，再对其余 $n_j$ 用前一项的紧参数估计，遂得 (7)。

## 3. 合并和相对吸收

各组规范按 L08n §3 同步：把上行左酉记为 $U_i$，下行基固定，$C_i=U_i C$，且 $P$ 同步共轭。取一组 $\mathcal E_{i_0}\le E/(1+\Delta)$ 作共同规范。若某组原有下行酉，可同时共轭恢复下行基。因
$$
 \|(U_{i_0}U_i^*-I)Q^{t/2}\|_2^2\lesssim \mathcal E_i+E,
$$
$N_j$ 的 $b_Y$ 量可按准三角转回共同规范，$z_j K_X(N_j)$ 不变；$D_s$ 直接用 (8)。由 $1+n_j$ 有界，得到
$$
 \mathcal D+b_X(D_s^*)+K_Y(D_s^*)+
             \sum_j\mu_j[z_j K_X(N_j)+b_Y(N_j)]\lesssim E .
 \tag{9}
$$
只剩 (6) 的 $\Delta$ 误差。在共同规范有
$$
                           |J+L_G(D_s^*)|\lesssim\mathcal D .
 \tag{10}
$$
上一节已可把 $D_s$ 换为 $X$。在 $P,Q$ 双谱基写 $C_{xy}=x I_{xy}+B_{xy}$，$I_{xy}$ 是基重叠矩阵。则 $J+L_G(X)$ 的常数部分逐格系数为
$$
    \ell(x,y)x^2-2x^{K+1}+2c x^t
            -[\omega x^t+(K-1-\omega)y^t]/t.
$$
它在 $x=y$ 的值和一次导均为零（$\partial_y\ell(x,x)=(K-1-\omega)x^{K-2}$）。故其绝对值 $\lesssim(x^{t/2}-y^{t/2})^2$。交叉部分的半系数 $x\ell(x,y)-x^K$ 的平方除以 $\ell$ 也有同一上界。这两个比较按 $x+y=1$ 归一，近对角用 Taylor，其余用紧性。平方项为 $\ell|B|^2$，故 (10) 成立。

由 (6)、(9)、(10) 先固定足够小的 $\varepsilon$，则 $\mathcal E\ge E/2$。所有估计只在给定主式上运作，未假设虚拟组重建真实矩阵。现按 L13f §5 回到唯一的真实表：L08g (9) 用真实半正定性给 $k^{t-2}\|C-Q\|_t^t\lesssim E$；配平项沿用 L13b (2) 和 L13 (6)；L13 (9) 的真实主槽相对损失为 $O(k^{1/t})$，迹余差按 $t<4,t=4,t>4$ 分别为相对 $O(k^2),0,O(k^{2/t})$。取 $h_*$ 足够小使这些损失均可吸收，即得原下界。这里 (7)–(10) 只用给定形状和权，不要求不同组的最优交叉块或最优试探互相吻合。

## 4. 可直接检查的真实表族

取 $K=3$（$p=8/5$），$A=1/2,\ B=1$，则 $L=7/8,\ R=1/14$。设 $s=1/2,\ n=1/56$，于是 $r=1/28$，而 $L(1+n)=57/64>1/(K-1)$。令 $0<e<1$，
$$
 z_1=eL,\quad z_2=L(1+r),\qquad
 \mu_1=e/256,\quad \mu_2=1+n-\mu_1 .
$$
(3) 成立；$z_1$ 可任意小。并有
$$
 L\sum\mu_j/z_j\le 1/256+57/58<1,\qquad n/s<R .
$$
对固定 $e$ 取充分小的 $k>0$，令 $H_0=(M^K)_{12}/k$。构造正列 $V_{2j}^2=A H_0\mu_j/z_j,\ V_{1j}=k z_j V_{2j}/A$，负列 $V_{13}^2=B H_0 n/s,\ V_{23}=-k s V_{13}/B$，主槽均取正。交叉积之和恰为 $kH_0$。上述严格余量给两行平方和各小于 $(M^K)_{ii}$，用各一纯轴列补足即有 $VV^\top=M^K$。$MV$ 非负，故取 $C_{\rm orig}=MV$ 确有 $J_p(C_{\rm orig})=V$。这说明参数来自真实标量表、不是仅在虚拟主式上成立；不据此断言其它充分条件都不能覆盖该例，也不作原题全解宣称。
