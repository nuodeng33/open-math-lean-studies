# 用同一张显式 Kummer 得到交叉积分中真正的三秩外积

接 [七向](kummer-three-seven.md)、[六秩全扩张](kummer-three-six.md) 及主册 603–609。下面给出所需分解及交换迹的证明。采用 $k=1$，$G=(1,\nu)^*\widehat{\mathcal F}$，$\nu=\operatorname{diag}(1+\mathrm i,-1+\mathrm i)$。记 $U=D_C$。将旧六轴按
$$
       \sum_{i=1}^6\epsilon_i X_i q_i^*
                 =\sum_{i=1}^6\epsilon_i \Xi_i q_i
$$
重新标记，故 $\Xi_1=X_1,\ \Xi_4=-X_4$。有实际光滑中心
$$
         w_\delta=\Xi_1-\delta\Xi_4,\qquad
                    T_C-\delta U,\qquad 0<\delta\ll1 .
$$
不能把 $jT_B$ 自己用作光滑 Kähler 类。$q_i^*$ 的坐标都仅差有理正交换基，$\sqrt2\Xi_i$ 有理。

## 一　不变对角核

[七向稿](kummer-three-seven.md) 中 $\mathscr T=R^1\int \mathcal I_{\mathcal Z}L_B P_{L_B}$ 的每个 $B_t$ 切片对 $T_B+\delta D_B$ 稳定。确实沿 $\hat f$ 拉回再扭固定线后就是三秩核第四节的稳定切片，极化拉回只变正比例。该族在模同构意义下由 $Z_z$ 标记，且导数单射。因为等价将一次形变群同构，点理想的平坦形变到丛形变的遗忘映射是单的。直接看双数族，若理想抽象形变平凡，则双对偶的平凡线和到其中的包含一起平凡，因 $\operatorname{Hom}(I_Z,\mathcal O)=\mathbb C$。参数 $X$ 是长度二 Hilbert 空间的和零纤维。故沿 $X$ 的导数亦单。

反演 $t\mapsto-t$ 对整个 $\mathscr T$ 有标记。十六个二挠点上每个纤维的反演迹绝对值为一。可直接用 $\mathscr T$ 的短正合列，在 $z$ 一般处子端的两枚点纤维互换无迹，商端一维。迹在连通 $X$ 上不变。设 $\Delta_X$ 为 $X^2$ 的对角。按参量取不变部分，则
$$
  R\Gamma_{B_t}(\mathscr T_z^\vee\mathscr T_{z'})^{\langle-1\rangle}
       \simeq \mathcal O_{\Delta_X}[-2].                       \tag{1}
$$
左边是 $X^2$ 上的相对复形。普通 Euler 数为 $-4$，由理想的 Mukai 配对或第一份正合列即得。[等变 Lefschetz 公式](https://arxiv.org/abs/math/0411213) 给反演交替迹 $16/4=4$，所以不变部分的 Euler 数为零。非对角处零次与二次因切片稳定不同构均消失，故全部消失。对角处零次、二次不变部分各一维，因反演保持二形式，所以一次维数二。取局部最小自由复形，三项秩依次 $1,2,1$。第一箭头的线性项是两侧恒等映射的延拓障碍，即两个变形类之差。由前段单射性，它在对角的两个法向上线性无关。第二箭头首阶由 Serre 对偶给出同一差类与一次类的迹配对。反演保配对，故不变部分上非退化。于是第一箭头的两个分量生成对角理想，第二箭头是相应 Koszul 关系乘一单位。顶项沿对角的迹给出全局平凡化，证得 (1)。

## 二　七十二秩真丛

取一枚非平凡二挠特征 $\chi$，选
$$
 Z=\tfrac14\sum_a\chi(a)E_a,\qquad
 c_1L=-3e+Z=-2jD_B+\tfrac12\sum_{\chi(a)=+1}E_a .
$$
由[六秩全扩张第二节](kummer-three-six.md) 最后一项为整，且 $e,Z$ 均平方负二，互相正交并垂直旧六轴。记 $z=x-y,w=x+y$，
$$
              D=R^1\!\int_X G_z G_w L.
$$
每个 $G_z$ 的曲面稳定项在去中心 $e$ 后有 Mukai 向量 $(r,U',0)$，满足 $\|U'\|\le1$，其中 $\|V\|^2=-(V,V)/2$。秩一时只能是 $U'=-e$。若积分纤维有零次或二次，等斜率多稳定性和 Serre 对偶要求两位置某对等秩稳定项满足
$$
               U'_z/r+U'_w/r=e-Z .
$$
$ r\ge2$ 时左端范数至多一，右端 $\sqrt2$，秩一时左端为 $-2e$，均不可能。由换底与[主册 605 的局部指标论证](../605-低秩旁因子在全部切片上仍只留中次.md)，所得为超全纯丛。

记 $Q_{zw}=\sum_{i\le6}\epsilon_i q_i(z)q_i(w)$。因 $2e+c_1L=-e+Z=:d$，有 $(d,d)=-4,(d,e)=2$，从而 $e^d\operatorname{td}(X)=1+d$。将[一次变换的陈表](kummer-three-seven.md) 在两位置相乘、积分，得
$$
 \begin{aligned}
  -\frac1{36}\operatorname{ch}(D)
       &=-2+2(p_z+p_w)+Q_{zw}-8p_zp_w,\\
  \frac1{72}\operatorname{ch}(D)
       &=(1-8p_x)(1-8p_y).
 \end{aligned}                                                    \tag{2}
$$
第二式用 $16(p_x+p_y)=2p_z+2p_w+Q_{zw}$ 和 $16p_xp_y=p_zp_w$，由 $x=(z+w)/2,\ y=(w-z)/2$。故实双次数 $(2,2)$ 项消失。

超全纯曲率在每个曲面因子上为本原。将 $\operatorname{tr}F^2$ 与 $\omega_x\omega_y$ 积分，纯位置平方因次数而无贡献，两位置纯部分交叉因本原也无贡献。所余为混合曲率的范数平方乘固定非零常数，按 Kähler 酉标架的 $(1,1)$ 交型即可。因此混合曲率逐点零，两因子平行移动可由矩形交换。联合和乐的各不可约项遂给出两个位置不可约项的真实外积。

## 三　所有外积因子在同一轨道

先在 $B^2$ 上考虑
$$
 D_\mathscr T(H)=R\!\int_X H(s)\,\mathscr T(s,z)\,\mathscr T(s,w)
$$
其中 $H=L\otimes M^2$，$M=\mathcal O_X(jD_B)$，已吸收两次曲面扭线。对两个位置各取反演不变，由投影公式、(1) 和 K3 上 Serre 对偶，自同态空间为
$$
 \mathbb H^0\left(X^2,H_s^\vee H_t\otimes
          \mathcal O_{\Delta_X}\otimes^{\bf L}\mathcal O_{\Delta_X}[-2]\right)
   =H^0(X,\operatorname{End}H)=\mathbb C .
$$
确实两次不变核各移 $[-2]$，对偶化首枚曲面积分给 $[2]$，最小上同调次数正为零，取到的 $\operatorname{Tor}_2$ 为 $\det N^\vee_{\Delta_X}$，在 K3 上平凡。

把 $D_\mathscr T(H)$ 送到 $D$，移位不影响零次自同态。沿 $\hat f\times\hat f$ 拉回，加入两个核平移的不变性，这恰取回原自同态，因为有限 étale 等源的平凡特征标部分是结构层。各边张一条 $L_C$ 后，保留操作变为平移再张平坦线。沿两位置 Fourier 等价后交换平移和平坦扭，反演仍为反演。再沿 $\nu\times\nu$ 和最后的和差等源拉回，每次加入核平移的不变性，原有平移任取一枚提升，平坦线直接拉回。最后两处反演分别由 $(x,y)\mapsto(y,x),(-y,-x)$ 提升。如此逐次取不变部分就能恢复 (1) 给出的标量空间，不依赖任意提升间是否严格满足群关系。

若稳定等型项有两条这样的轨道，轨道投影便为非标量共同不变元，矛盾。故各稳定外积项重数相同，所有操作对单因子只施以平移、平坦扭、负号和交换次序。两位置的每秩首类只可能是 $(d_1,d_2)$ 或 $(d_2,d_1)$。和为零给 $d_1=-d_2$，(2) 中实双次数 $(2,2)$ 为零给 $-d_1\otimes d_1=0$，所以均为零。两位置每秩点费用 $a,b$ 也只差交换，由各位置平均和顶次得 $a+b=16,ab=64$，故 $a=b=8$。

## 四　只用三挠和交换迹确定两个秩

在 $z=0$，$G_0=Q_1\oplus Q_5$，其中 $Q_1=\mathcal O_X$。反演两特征相反。确实按[全扩张](kummer-three-six.md) 中的 $N_0=\pi_*\mathcal O_{\widetilde B}$，反演 $\eta\mapsto-\eta$ 在子端 $L_B^3(s)L_C^{-1}(fs+\eta)$ 的两层间交换 $s$ 和 $-s$，差一共同线标记。故在 $\eta=0$ 时两条线特征相反，秩五稳定项含第二条线，所以作用为相反的标量。令 $U_1=-e,U_5=e$。由 Mukai 配对
$$
          -\chi(Q_jG_{2x}L)=6(2j-(U_j,d)).
$$
两特征的维数为 $24,48$。故在 $x=y$ 上，来自 $z$ 反演的交换同构有绝对值 $24$ 的迹。

交换不保持的等型组无迹，因此至少有一份稳定外积被保持。其两因子同构，故由轨道传递性所有等型组都有相同的两端秩 $r$。设总份数含重数为 $n$，则 $n r^2=72$。若 $3\nmid r$，考虑 $\ker\hat f$ 的九元三挠群。在张 $L_C$ 后平移作用的附加扭线由 $\phi_{L_C}$ 给出，在三挠上单射。沿 Fourier 交换平移和扭线，沿度四等源 $\nu$ 拉回，得到一个九元三挠子群 $P$ 及单射 $\lambda:P\to\widehat C[3]$，满足
$$
                     t_p^*G\simeq G\otimes\mathcal P_{\lambda(p)}.
$$
$z,w$ 同移或反移使 $D$ 在 $x,y$ 各自独立保持这样的操作，扭线参数为 $2\lambda(p)$。一个因子的行列式平坦，若 $3\nmid r$，在九个操作下行列式各异。两个位置独立，将产生至少八十一份不同外积，与秩七十二矛盾。因此 $3\mid r$。

交换保持的等型组上，将两因子识别后，此同构为通常交换乘重数空间上的对合。交换在 $V\otimes V$ 上迹为 $r$，所以 $24\le nr=72/r$，给出 $r\le3$。遂 $r=3$，且迹不等式每一步都取等。故所有标签均被保持，重数空间上的作用为同号标量。由两特征维数辨别正负块，
$$
 \boxed{
 D=\bigoplus_{i=1}^8V_i\boxtimes V_i,\quad
 \frac{\operatorname{ch}V_i}{3}=1-8p,\quad
 R^1\!\int_X G_{2x} L=\bigoplus_i\bigwedge^2 V_i .
 }
$$
这里只计重数，无需事先知道八个标签互不相同。所得 $V_i$ 对 $T_C-\delta U$ 稳定，且具有[实际线过滤](kummer-seventy-two.md)。
