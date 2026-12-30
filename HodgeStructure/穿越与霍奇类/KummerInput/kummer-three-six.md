# 六秩端是对一张明确的秩二 Kummer 族作全扩张

接 [三秩核](kummer-three-kernel.md) 和 [其一次变换](kummer-three-seven.md)，取 $k=1$。本篇以普通扩张证明六秩族的全部曲面切片，不需要跳跃长度估计。仍记 $j=\pi_*p^*$，$\Delta=\tfrac12\sum E_a$，
$$
     M=\mathcal O_X(jD_B),\qquad
     N_v=\pi_*p^*P_v,\quad v\in\widehat B .
$$
$P_v$ 为相应平坦线。记 $e=(4jD_B-\Delta)/6$。$M$ 的上拉为 $L_B^2$。

## 一　只用四份一次类

将三秩核式 (2) 在 $C_x$ 作一次 Fourier。子端在逆像上含 $L_C(x)$，商端含 $L_C^{-2}(x)$，对任一平坦扭都只有一次，维数分别为一及四。用 $P_{L_C}$ 标记 Fourier 参数 $\eta$，即实际平坦扭 $P_{L_C}(x,\eta)$。子端经积分后在吹起上的线为
$$
                 L_B^3(s)\, L_C^{-1}(fs+\eta).
$$
因 $f^*L_C=L_B^3$，除去参数常值线，就是 $P_{L_B}(s,-\hat f\eta)$。因此端点在 $X$ 上给出
$$
     0\to N_v\to\widehat{\mathcal F}_\eta
                            \to M\otimes W_\eta\to0,\qquad
       v=\phi_{L_B}(-\hat f\eta),\quad \dim W_\eta=4 .
 \tag{1}
$$
$\phi_{L_B}$ 是 $D_B$ 给出的同构。

(1) 对应的 $W_\eta\to\operatorname{Ext}^1_X(M,N_v)$ 是同构。右侧由投影公式为 $H^1(B,L_B^{-2}P_v)$，四维，零次二次都消失。若箭头有核，$M$ 将嵌入中项。但对 $w_\delta=X_1+\delta X_4$ 有 $(c_1M,w_\delta)=4\delta/(3\sqrt2)>0$，中项已由超全纯联络给出等斜率零多稳定，矛盾。故这是四维空间的全扩张。用导出记法就是
$$
   \widehat{\mathcal F}_\eta\simeq
      \operatorname{cone}\bigl(
        M\otimes R\operatorname{Hom}_X(M,N_v)\to N_v\bigr)
$$
至多差参数常值线。取任意 $N_v$ 的直和因子，按该项的相应 Ext 子空间作全扩张便得中项的直和因子。

## 二　所有直和项

若 $2v\ne0$，$N_v$ 去例外后拉回到 $B$ 是两份不同的平坦线 $P_v,P_{-v}$，被反演交换。因此 (1) 在 $w_\delta$ 下对小正 $\delta$ 稳定。确实在墙 $X_1$ 取等时，子层沿 $N_v$ 的部分只能空或全，沿 $M$ 的四份重数取常值子空间。若只取非零商端，原来的扩张在删去例外后分裂于该子空间，投到 $P_v$ 即与 $H^1(B,L_B^{-2}P_v)$ 的非零类矛盾。该类在 $B$ 去掉有限点后仍非零，因局部自由层沿余维二集的一次限制单射。任何其余真零度子层遗漏至少一枚 $M$，在正参数处转负。统一性与 [三秩核](kummer-three-kernel.md) 相同，使用 (1) 的整个有界族。

若 $v=0$，$N_0=\mathcal O\oplus\mathcal O(-\Delta)$。第一份与 $M$ 间的一次群零，因 $M^2=-4$，零次二次都零。故得到平凡线和秩五丛，后者为 $\mathcal O(-\Delta)$ 对四份 $M$ 的全扩张，按同一证明稳定。若 $v\ne0,2v=0$，写 $\chi_v$ 为反演线性化的二挠点号，取原点为正。两个特征线的首类是
$$
                 -\tfrac12\sum_{\chi_v(a)=-1} E_a,
                 \qquad
                 -\tfrac12\sum_{\chi_v(a)=+1} E_a .
$$
其平方均负四，与 $M$ 间的一次群各二维，仍由 Riemann–Roch 和投影公式的零、二次消失得到。各自对两份 $M$ 的全扩张稳定，因该线与 $X_4$ 的配对为 $-8/(3\sqrt2)$，每份 $M$ 为 $+4/(3\sqrt2)$，且墙上分裂被原一次类排除。对每份负线时上面 $H^1(B,\cdot)$ 的检验仍适用。先经该线所在的 $N_v$ 注入，拉回 $B$ 去点后投到 $P_v$，这仍是有限直像的伴随，原非零类不变。

于是每个稳定因子的 Mukai 向量恰为
$$
      e^e(n,U,0),\qquad
      (n,U)=(6,0),\ (1,-e),\ (5,e),\
                     \left(3,\ \pm\tfrac14\sum_a\chi_v(a)E_a\right).
$$
例如秩三项首类为 $2jD_B-\tfrac12\sum_{\chi=-1} E_a$，扣 $3e$ 即得后一列。这些结论全部在同一固定 Kähler 度量下成立，未把单独的跳跃纤维处理为一般稳定。

## 三　不同参数间的同态

(1) 的全扩张是对球面线 $M$ 的球面扭转。也可完全不用扭转定理。先有 $\operatorname{Hom}(N_v,M)=0$，这是全一次消失的反向 Serre 对偶。因此一个同态必须把 $N_v$ 送到 $N_{v'}$。任意给定这样的态射，商端之间的矩阵由沿 $\operatorname{Ext}^1(M,-)$ 的函子性唯一指定，并且给出相容扩张。提升间的差为来自 $M$ 到 $N_{v'}$ 的零次同态，故也零。

最后，$\operatorname{Hom}(N_v,N_{v'})$ 的维数恰为满足 $v'=\pm v$ 的符号个数。上界由删去例外后拉回 $B$，用 Hartogs 延拓到平坦线直和并取反演不变得到。相同及反号参数都有实际同构。两号都到达时，恒等和反演在上述两个直和线上的符号相反，故独立。变换参数再拉回度四的 $\nu$ 时，四个原像和 $\ker\hat f$ 的九个原像都应保留。
