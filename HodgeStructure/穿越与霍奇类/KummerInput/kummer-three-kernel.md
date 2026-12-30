# 一份只用两条线之间一次上同调的三秩核，点费用可取二

本组只需 $k=1$。以下也给出一般正整数参数的陈表。$p_X,p_C$ 均表示积分为一的点类。

## 一　输入

取 $C=E^2$，$B=(E')^2$，取一个度 $3k$ 的椭圆等源并在两份上同时施以它，记为 $f:B\to C$，对偶为 $\hat f$。均用主积极化识别对偶，故 $\hat f f=f\hat f=[3k]$。例如 $E=\mathbb C/(\mathbb Z+\mathrm i\mathbb Z)$，可取 $E'=\mathbb C/(\mathbb Z+3k\mathrm i\mathbb Z)$。两面各记 $L=\mathcal O(1,-1)$，$D=c_1L$，$T=c_1\mathcal O(1,1)$，椭圆因子上的线取原点为除子。对线丛记 $P_L(u,v)=L(u+v)L(u)^{-1}L(v)^{-1}$，在原点刚性化。取
$$
       Q=L_B^2(s)L_C^{-2k}(x),\qquad
       R_\pm=L_B^3(s)L_C^{k}(x)\,P_{L_C}(fs,\pm x).
$$
此时 $R_\pm Q^\vee$ 的类等于 $L_B(s\pm\hat f x)$。若 $f,\hat f$ 的对称线代表差平坦线，以下先取奇数 $k$，这时原点除子的等源逆像之和为零，无此差。一般 $k$ 直接将 $L_C^{k}$ 与 $L_C^{-2k}$ 作同一选择。保持 $R_\pm$ 不变，以 $Q=L_B^2(s)L_C^{k}(x)(\hat f^*L_B)^{-1}(x)$ 取代，保证商线精确等于 $L_B(s\pm\hat f x)$。此替换不改 $Q$ 的数值类。

只反演 $s$。$Q$ 取 $L_B^2$ 的平方线性化，在全部二挠点纤维为正。两枚 $R$ 被交换。因
$$
     \operatorname{Ext}^1(Q,R_\pm)
              = H^1(B,L_B)=\mathbb C ,
$$
在一侧取非零元，另一侧由反演运来，即有等变扩张
$$
            0\longrightarrow R_+\oplus R_-
              \longrightarrow\mathscr F\longrightarrow Q\to0 .
                                                                    \tag{1}
$$
上式的上同调用 $s\pm\hat f x$ 和 $x$ 作坐标。记 $p:\widetilde B\to B$ 为十六点的吹起，$\pi:\widetilde B\to X=\operatorname{Km}(B)$，$j=\pi_*p^*$。记 $F_a,E_a$ 为例外曲线及其像，$\Delta=\tfrac12\sum E_a$，$F_\Sigma=\sum F_a$。取
$$
                 \mathcal F=(\pi_*p^*\mathscr F)^+ .
$$
它为秩三丛，且实际正合列为
$$
        0\longrightarrow \mathcal R=\pi_*p^* R_+
          \longrightarrow\mathcal F\longrightarrow\mathcal Q
          \longrightarrow0,\qquad c_1(\mathcal Q)=jD_B-2kD_C .
                                                                    \tag{2}
$$
此处与以下省略 $C$ 上恒等。商端在固定点处全正，故直接下降。交换的一对取不变等于单份的普通有限直像。

## 二　六枚轴与一枚新方向

取 $C$ 上主册 557 的六枚二式 $q_i$，$q_1=T_C,q_4=D_C$，令 $\theta_i=f^* q_i/(3k)$。它们保持交型，$\theta_1=T_B,\theta_4=D_B$。令
$$
 \begin{aligned}
  X_i&=j\theta_i/\sqrt2\quad(i\ne4,\ i\le6),\qquad
  X_4=-\frac{jD_B+\sum E_a}{3\sqrt2},\\
  d_0&=(4jD_B-\Delta)/3,\qquad e=d_0/2.
 \end{aligned}
$$
前三枚平方二，后面三枚及 $e$ 平方负二，七枚互相正交。令 $\gamma=\sum_{i=1}^6\epsilon_i X_iq_i/2$。则 $c_1(\mathcal F)=3d_0$，而
$$
 \boxed{\qquad
  e^{-d_0}\operatorname{ch}(\mathcal F)/3
    =1-p_X-2k^2p_C+4k^2p_Xp_C
           -\sqrt2 k\,\gamma+2k^2 e\,p_C .
       \qquad}                                                       \tag{3}
$$

可在 $\widetilde B\times B$ 上将 $x=f(t)$ 拉回核对。记 $D=D_B(s)$，$U=D_B(t)$，$C_0=D_B(s+t)-D-U$。将普通二重直像拉回，向原线丛求值，核是换层所得线丛再减分支除子 $F_\Sigma$。这是因为两份拉回在分支上同值，在局部二次覆盖 $z\mapsto z^2$ 上差值被 $z$ 整除。因此 (3) 左侧在乘 $3$、恢复中心后等于
$$
 e^{2D-6k^2U}
  +e^{3D+3k^2U+3k C_0}
  +e^{3D-F_\Sigma+3k^2U-3k C_0}.
$$
$C_0 F_a=0$，$D^2=-2p_{\widetilde B}$，$F_\Sigma^2=-16p_{\widetilde B}$。又
$$
     C_0^2=-\sum_i\epsilon_i\theta_i(s)\theta_i(t)-2DU,\qquad
     \int C_0^4=24 .
$$
扣掉曲面中心 $(8D-F_\Sigma)/3$，$k=1$ 时点项为 $-6p_{\widetilde B}-54p_{B_t}$，三次项为 $(72D-9F_\Sigma)p_{B_t}$，四次为 $216p_{\widetilde B}p_{B_t}$。混合项对于 $i\ne4$ 为 $-9\epsilon_i\theta_i(s)\theta_i(t)$，$U$ 前为 $-3D-3F_\Sigma$。一般 $k$ 在 $t$ 的实 $j$ 次再乘 $k^j$。用 $\pi^*p_X=2p_{\widetilde B}$、$f^*p_C=9k^2p_{B_t}$ 即得 (3)。

## 三　原始与下降后均稳定

在 $B\times C$ 上先用 $T_B$ 和 $T_C+\varepsilon D_C$ 的任意固定正倍积度量。$\mathscr F$ 在 $\varepsilon>0$ 充分小时稳定。中心各分次线零斜率且不同构，(1) 的商端同时强迫两终端。每个终端的 $C$ 方向斜率为负，商端为正，整体为零。墙处严格低的子层由下述统一界排除。

在 $X\times C$ 用真正的匹配
$$
                  w_\varepsilon=X_1+\varepsilon X_4,\qquad
               P(w_\varepsilon)=T_C+\varepsilon D_C .
$$
$\pi^*w_\varepsilon$ 在十六条负一曲线上均严格为正，小正参数时为丰沛射线。曲面端每秩首类为
$$
       \mu_X(\mathcal Q)=jD_B,\qquad
       \mu_X(\mathcal R)=\tfrac32jD_B-\tfrac14\sum E_a .
$$
与 $X_4$ 配对分别为 $4/(3\sqrt2)$ 和 $-2/(3\sqrt2)$，与 $X_1$ 均正交。环面端每秩首类分别为 $-2kD_C,kD_C$，倾斜后斜率同样一正一负，整丛两面均为零。

在 $\varepsilon=0$ 的墙处先删去例外，拉回二重覆盖并在原始 $B\times C$ 上饱和，比较墙处斜率。总空间上的除子沿例外改动的项与墙类的高次幂配对为零，故墙斜率只差正比例。沿扩张子端的交在饱和后、与商端的非零像在饱和后，斜率均至多零。若同时取等，前者是两条相异稳定线的部分和，后者非空时必为全商线。若缺一条子端，扩张投到此条后将在余维二外劈开，违反局部自由层沿余维二删去后一次上同调的单射性。两条终端被交换，等号时只能同取或都不取。若还取商端，因两枚箭头非零就必须全取。故任何真低秩非零饱和子层在墙处取等时只可能为完整 $\mathcal R$。其斜率已严格转负。取任意使墙处积类在有理射线上的正比例，于是 $\mathcal F$ 稳定。

所用统一界如下。设 $H_t=(1-t)H_0+tH_1$，$H_0$ 是墙上的有理半丰沛类，$H_1$ 丰沛，维数为 $b$。给定全族嵌入若干份同一正线 $P$，子层秩 $j$，则其行列式数值为 $jP-D$，$D$ 有效。由混合交数非负，
$$
 D\cdot H_t^{b-1}\ge(1-t)^{b-1}D\cdot H_0^{b-1}.
$$
故 $t$ 处子层斜率至多为 $(1-t)^{b-1}$ 乘原斜率加固定 $O(t)$。$H_0$ 有理、秩有界，原严格低的斜率有统一缺口。沿取等项的饱和子层由其一般点唯一决定，前一段的分类在删去例外后即可识别它。因 (3) 的二次项同步不变且 $d_0$ 垂直六轴，主册 537 的能量等式给超全纯酉联络。这里用的光滑中心是 $w_\varepsilon$ 的正三面，不是在墙上放置光滑 Kähler 度量。

## 四　每个环面切片都稳定

在第三节选一个充分小的无理 $\varepsilon>0$。上式超全纯联络保证任意点 $s'\in X$ 上 $\mathcal F_{s'}$ 均为等斜率零的多稳定丛。若分裂，秩三必有一条零斜率线 $N$。因 $\varepsilon$ 无理，$N$ 的首类与 $T_C,D_C$ 分别正交。$\mathcal R_{s'}$ 在非分支点是两条首类 $kD_C$ 的线的直和，在分支点是同类两条线的逐次扩张，由非约化逆像的两步过滤即得。二者对本极化严格负，故 $N\to\mathcal F_{s'}$ 复合至 $\mathcal Q_{s'}$ 必非零。然而两条线均与 $T_C$ 交为零，非零同态将迫二者同构，又与 $D_C$ 的配对不符。矛盾。

以上证出全部切片同时稳定。特别所有平坦扭转后都只有一次上同调，秩为 $6k^2$。若需切换到附近有理匹配极化，固定有界族时斜率墙的统一性也可由把这些丛同时嵌入充分正线的直和及行列式有界说明。本篇不要求把中心移动到 $T_C$ 本身。

## 五　曲面切片及十六种分裂

对固定 $x\in C$，置 $r=\hat f x$。在原来 $B$ 上两终端线概为 $L_B^3\otimes P_{L_B}(\cdot,\pm r)$。若 $2r\ne0$，它们不同构且被反演交换。两条一次类在固定 $x$ 的曲面上仍非零，因为来自 $s\mapsto s\pm r$ 的平移。由第三节同一墙处论证，曲面切片稳定。这里可把小正区间选到对全部这些 $x$ 一致，因实际族在整个乘积上可嵌入充分正线丛的直和，余核局部自由，限制到任何 $x$ 仍给相同数值上界。

若 $r\in B[2]$，两终端在 $B$ 上同构。此时 $\mathcal R_x$ 有两个下降线项。在 $B$ 上取 $L_B$ 的反演标记使 $H^1(B,L_B)$ 为负，固定点号记 $\sigma_0(a)$。按椭圆因子唯一截面或 Lefschetz 公式，正十负六。平移 $r$ 后令 $\sigma_r(a)=\sigma_0(a+r)$。相应的终端线在 $B$ 上可取
$$
             L_B^2\otimes t_r^*L_B ,
$$
因为 $r$ 二挠。两种反演号是 $\pm\sigma_r$。正取 $\sigma_r$ 的那份与 $Q$ 间的一次群变负，所以从等变 (1) 传来的扩张在此为零。它是一个实际的直和项，记为 $L_r'$，
$$
                 c_r=c_1(L_r')=
             \tfrac32 jD_B-\tfrac12\sum_{\sigma_r(a)=-1}E_a .
$$
另一份有十个负号，它接到 $Q$ 的一次类非零，因原始两份箭头非零而第一份投影零。其下降扩张也非零，否则在删去例外后拉回分裂，延拓有矛盾。两条终端线与 $X_4$ 配对分别为零和 $-4/(3\sqrt2)$。商端为 $4/(3\sqrt2)$。因此余下的秩二扩张由同一墙处判据稳定。

置 $Y_r=c_r-d_0$。则
$$
   Y_r=\tfrac16jD_B-\tfrac1{12}\sum_a E_a
                           +\tfrac14\sum_a\sigma_r(a)E_a,\qquad
   Y_rY_s=-2\delta_{rs},\quad \sum_rY_r=4e .
$$
确实 $\sigma_0$ 在两椭圆因子分别是一枚特别号和三枚相反号的乘积，十六个平移逐对正交。每个非平凡二挠特征 $\chi$ 满足
$$
                \tfrac14\sum_r\chi(r)Y_r
                         =\pm\tfrac14\sum_a\chi(a)E_a ,
$$
由两个四元群上的非平凡或平凡 Fourier 系数绝对值均为二即得。故余下十五枚正交负方向已在十六种真实切片中给出。它们尚需送入同一稳定丛的混合项，这一步没有从切片分解自动得到。
