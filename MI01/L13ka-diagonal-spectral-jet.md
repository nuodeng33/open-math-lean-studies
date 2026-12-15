# L13k-a：负预算分摊在等谱处的一致二阶余量

**命题。** 沿用 [L13k](L13k-scalar-budget.md) 的全部参数和统一权 (1)。对实 $K\ge8$ 及固定紧参数，存在 $\delta,c_*>0$，使 $|X-1|\le\delta$ 时，L13k (6) 成立。常数与实际正列数、各自的 $z_j$、权下限和矩阵维数无关。$X$ 是双谱比。下文不处理等谱附近及两个端部以外的紧区，**不据此宣称下界在大指数成立**。经典证明，未 Lean，未主张首创。

## 1. 从二阶导提取一个有理均值

写 $c=K/2,\ T=C-(1+c)m,\ l=tm/2,\ h(\lambda)=1+c(1-\lambda)$，定义
$$
 \gamma=\frac{l}{T-l},\quad
 C_{\rm lin}=1-(2+c)C+[1+c(9/2-\sigma)]m,\qquad
 \mathscr Q(v,\lambda)=v^2\frac{h(\lambda)+\gamma}{1-mh(\lambda)v}.
$$
这里 $l$ 为字母，非下标。$m\le1/t$，由 $G_K(a)\ge K a^K$；故
$T-l=1+(1-m)\omega-3m/2>0$。以下会用 $m t/H<1/5$，由 §2 给出。在 $v=b_j,\lambda=\lambda_j$ 时 $v h(\lambda)\le t/H$：由 $G_t^{-1}$ 的凸性在 $1$ 处的切线即有 $t/G_t(\lambda)\ge1+c(1-\lambda)$。这里上标 $-1$ 表示倒数；凸性证明见 [L08p](L08p-moving-tangent.md) §3，亦可直接微分。

取 $s=X-1$。L13k (5) 的 $F_j$ 有
$$
 F_j(1+s)=1-m_j+(r_j-Km_j)s+Q_j s^2+O(|s|^3),\qquad
 \sum\pi_j Q_j\le C_{\rm lin}+T(T-l)\sum\pi_j\mathscr Q(b_j,\lambda_j).
 \tag{1}
$$
三阶余项的一致性见 L13k (8)–(9) 后的说明。现核二阶上界。

省列下标，暂记 $r=r_j,\ z=z_j,\ v=b_j,\ u=m v,\ d=1-u,\ n=1+z,\ \lambda=z/n$。$C v=1+r$。令
$$
 A=1-zs,\qquad W_1=n\theta(\widetilde Y-1),\qquad B_1=n B(\widetilde Y),\qquad \tau=u X^K .
$$
在 $(\xi-\psi,\psi)$ 中对 L13k (5) 配方，近 $X=1$ 得
$$
 F_j=\frac{(1-\tau)^2}{A+W_1}+
     \frac{(W_1+\tau A)^2}
           {(A+W_1)[A W_1+B_1(A+W_1)]}.
$$
由 L13k (4)，
$$
 A+W_1=d-(r+Ku)s+c[z-r-(K-\sigma)u]s^2+O(s^3),
 \qquad W_1+\tau A=(zd-r)s+O(s^2).
$$
此处先逐列展开，不要求中间式的余量一致。于是 (1) 中的系数恰为
$$
 Q_j=\frac{r^2}{d}-c[z-r+(K+\sigma-2)u]
             +\frac{(zd-r)^2}{d[d B_1(1)-u]}.
 \tag{2}
$$
$\widetilde Y(1)=1-tu/n$；$B(0)=1/K,\ B(1)=2/K$，用 L13k §3 的凹性得
$B_1(1)\ge (2n-tu)/K$。令 $\chi=v(l+cm/d)$，则
$d B_1(1)-u\ge d(n-\chi)/c>0$：确实
$$
        T v+c m v=(C-m)v,\qquad
        (C-m)v/n+m v\le(C+Ka m)/H<1 .
$$
这里按 [L13k 勘误](L13k-erratum.md) (2′) 取 $H>C+K(E+a\sigma m)\ge C+Ka m$。
前一不等式将左侧乘 $H$，得到
$$
  (C-m)(1-\lambda^t)+mG_t(\lambda)
        =C+m\lambda G_K(\lambda)-(C-m)\lambda^t
        \le C+Kam .
$$
确实 $G_K(\lambda)\le K$，且由 Young 有
$K\lambda\le t\lambda\le Ka+\lambda^t/a^K$，
$m/a^K=\sigma/g\le1\le C-m$。
故 $n-c m v/d>T v/d>l v$。在 (2) 按此减小分母，再用 $zd-r=nd-(C-m)v$ 展开，得到
$$
 Q_j\le 1-(2+c)C v+[1+c(9/2-\sigma)]m v+
 v^2\left[\frac{T^2}{d}
       +c\,\frac{(T/d-l)^2}{n-\chi}\right].
$$
由 $n-cm v/d>T v/d$，最后的分式不超过
$(T/d)(T/d-l)/(n-cm v/d)$。于是方括号上界为
$$
 \frac{T^2[1+c/n]-c T l/n}{1-m v[1+c/n]}
    =T(T-l)\frac{h(\lambda)+\gamma}{1-m v h(\lambda)} .
$$
用 $\sum\pi_j b_j=1$ 即得 (1)。

## 2. 两个统一常数

设 $\Omega(x)=xG_t'(x)/G_t(x)$。需要
$$
  (1+c)mt/H_0\le\frac1{2[1-(9/10)^9]}<2\sqrt2-2,\qquad
       \Omega(\lambda_0)>\frac{K\gamma}{1+\gamma}.
 \tag{3}
$$
这些严格界对 $H$ 和 $\beta=Z/(1+Z+\epsilon)$ 分别代替 $H_0,\lambda_0$ 仍保留右侧严格性，取 $\epsilon$ 一致充分小即可。特别 $mt/H<1/5$。

先证第一式。$0\le\Omega(x)\le K/2$ 对 $0<x\le1$ 成立：$G_t(e^v)$ 由 L13k §1 的积分可见关于 $v$ 对数凸（各正被积函数对数凸，再用 Hölder），且 $\Omega(1)=K/2$。固定 $a$ 时
$$
        \partial_{\log\sigma}\log(m/H_0)
                  =1-m-\Omega(\lambda_0)m/(1+Z)>0 .
$$
当 $\sigma=1$，$g=G_t(a)$，且
$$
 \partial_{\log a}\log(m/H_0)
   = K-\Omega(a)-\Omega(\lambda_0)\frac{1+\Omega(a)}{1+Z}\ge0 .
$$
用了 $G_t'(a)\le G_t(a)^2$，因为倒数凸且在零端右导 $-1$。故第一式的左边最大在 $a=\sigma=1$，为
$1/[2(1-(t/(1+t))^t)]$，而 $(t/(1+t))^t$ 随 $t$ 递减，得证。

第二式的右侧为
$$
       \frac{Kt\sigma b}{2G_t'(a)+K\sigma b},
$$
因为 $G_t'(a)=G(1+\omega)$。由 $\lambda_0/a\ge G_K(a)/G_t(a)\ge K/t$，且 $H_0$不超过
$(t+1)[1-(t/(1+t))^t]<3t/4$，只须再压低两个导数。由积分把 $s$ 与 $1-s$ 配对取几何均值，
$$
 G_t'(x)=tK\int_0^1 s(1-s+sx)^{K-1}ds
          \ge\frac{\pi}{8}\,tK\,x^{(K-1)/2}.
$$
由此 $2\lambda_0 G_t'(\lambda_0)G_t'(a)/(H_0 K t b)$ 至少为
$$
 \frac{\pi^2 K}{24}\left(\frac Kt\right)^{(K+1)/2}
       \ \ge\ \frac{\pi^2 K}{24}\left(\frac Kt\right)^K>1 ,
$$
用 $(1+1/K)^K<e<3$ 和 $\pi>3$。这即给 (3)。

## 3. 倒数斜率的支撑平面

本节证
$$
 \sum\pi_j\mathscr Q(b_j,\lambda_j)
       \le\mathscr Q(1,\beta)
       =\frac{h(\lambda_0)+\gamma}{1-m h(\lambda_0)}+O(\epsilon).
 \tag{4}
$$
取 $v_0=G_t(\beta)/H\le1$。对 $0<\lambda<1$ 写
$$
       y=\frac{G_t(\lambda)}{G_t(\beta)},\qquad
       M=m v_0,\qquad
       f(y,h)=\frac{y^2(h+\gamma)}{1-Mhy}.
$$
令 $h_0=h(\beta),\ h=h(\lambda)$。我们证明这个**切平面上界**，其中两个导数都在 $(1,h_0)$：
$$
 f(y,h)-f(1,h_0)-f_y(y-1)
          \le f_h\,c\beta^2(1/\lambda-1/\beta).
 \tag{5}
$$
其右侧均值非正，因为 $1/\lambda_j-1=1/z_j$。同乘 $v_0^2$ 后，左侧均值使用 $\sum\pi_j b_j=1$。$\mathscr Q(v,\beta)$ 关于 $v$ 凸，故从 $v_0$ 到 $1$ 的一次切线不超过 $\mathscr Q(1,\beta)$，这就给 (4)。

证明 (5)。设 $s=\lambda-\beta,\ z=(y-1)/s$，这里的 $z$ 是归一化差商，非列斜率。$s=0$ 时 (5) 直接等号。将左边减去右边后乘
$(1-M h_0)^2(1-Mhy)/[s^2(1+M\gamma)]$，直接化为
$$
 h z^2-Kz-\frac{c}{\lambda}\{1-(1+c)M y\}
       +\gamma'\,z(z-c M y),
 \quad \gamma'=\frac{\gamma(1-M h_0)}{1+M\gamma}\le\gamma .
 \tag{6}
$$
这里 $h+c\lambda=1+c$。为压低这项，证明差商上界
$$
             0<z\le\frac{K}{1+\gamma+(K-1)(1-\lambda)/2}.
 \tag{7}
$$
按 $\Phi(\lambda)=[\lambda,\beta]x^t/G_t(\beta)$，有
$z=(1-\Phi(\lambda))/(1-\lambda)$。令 $r\in[0,1]$ 按密度
$t[(1-r)\beta+r]^K/G_t(\beta)$ 取值，$L=r/[(1-r)\beta+r]$。于是
$$
 \Phi(\lambda)=\mathbb E[1-L(1-\lambda)]^K,\qquad
 z=\mathbb E\{L G_K(1-L(1-\lambda))\}.
$$
$1/G_K$ 凸，在 $1$ 的导数是 $-(K-1)/(2K)$，故
$G_K'\ge (K-1)G_K^2/(2K)$。对上式求导、用平方均值即有
$\partial_\lambda z\ge(K-1)z^2/(2K)$。而
$$
 z(1)=\frac{t-G_t(\beta)}{(1-\beta)G_t(\beta)}
      =K-\Omega(\beta)<\frac{K}{1+\gamma}
$$
由 (3)。积分 $1/z$ 的导数即得 (7)。

写 $d=1-\lambda$，(7) 给 $(h+\gamma)z^2-Kz\le d z^2/2$。
于是 (6) 非正只需 $\lambda d z^2/K+(1+c)My\le1$。令 $u=Kd/2$，
$A=(1+c)m t/H<2\sqrt2-2$。由 $\sqrt\lambda\le1-d/2$、
$G_t(\lambda)\le t/(1+u)$，有
$$
 \frac{\lambda d z^2}{K}+(1+c)My
 \le \frac{2u}{(1+u)^2}+\frac A{1+u}
 \le\frac{(2+A)^2}{8}<1.
$$
第一步用 $\sqrt\lambda(1+Kd/2)\le1+(K-1)d/2$，第二步是关于 $1/(1+u)$ 的配方。(5) 得证。

## 4. 中心二阶预算确有严格差

由 (1)、(4)，还须
$$
 Q_*:=\frac{a^2 G_K''(a)}{2g}
 >
 C_{\rm lin}+\frac{T(T-l)h(\lambda_0)+Tl}{1-mh(\lambda_0)} .
 \tag{8}
$$
令 $\mathfrak D$ 为 (8) 的左边减去右边，再乘 $1-mh(\lambda_0)>0$。
下给一个仅有三组广义多项式的精确验证，无指数采样。对 $0<a<1$，有
$$
 \frac{4(1-a)^4g^2(1+Z)\mathfrak D}{K b(1+\sigma a-\sigma)}
      =(1-\sigma)^2 P_0(a)+2\sigma(1-\sigma)P_m(a)+\sigma^2 P_1(a).
 \tag{9}
$$
$P_0,P_m,P_1$ 这里仅是本节的广义多项式。表中第 $a^{iK+j}$ 行用 $(i,j)$ 标注，空项写零：
$$
 \begin{array}{c|rrr}
 (i,j)&P_0&P_m&P_1\\ \hline
 (0,0)&2&1&0\\
 (0,1)&0&1&2\\
 (1,0)&-2t^2&-(3K^2+6K+2)/2&-Kt\\
 (1,1)&4K(K+2)&(5K^2+10K+1)/2&K^2-K-1\\
 (1,2)&-2t^2&-(K^2+2K+6)/2&K(K+5)\\
 (1,3)&0&-t^2/2&-(K^2+3K+3)\\
 (2,1)&0&-(2K+3)/2&-t\\
 (2,2)&2&2K+3&K\\
 (2,3)&0&-(2K-1)/2&K+3\\
 (2,4)&0&0&-K
 \end{array}
$$
可直接用
$Q_*=[a^2 G-Kab]/[g(1-a)^2]-K(K-1)b/[2g(1-a)]$
与 $C=1+[(aG-Kb)/(1-a)+K\sigma b]/g$ 通分得到 (9)。保留 $b=a^K$ 作符号而非取 $K$ 为整数。独立复核脚本见 [check_l13ka.py](check_l13ka.py)。

三列在 $a=1$ 的零到三阶导数都为零，四阶导数依次为
$$
   4K t^2(K+2),\qquad 2K t(2K^2+2K-1),\qquad
            4K t(K^2-K-3),
$$
故皆恰四阶零。实 $K\ge8$ 时表中非零系数按升幂分别只有 $4,5,5$ 次变号，后两列最高系数负，在 $1$ 以上各必有一根；由广义 Descartes 规则，三列在 $(0,1)$ 都不能再有零点，且都为正。由 (9) 除去 $(1-a)^4$ 并连续取值，$a=1$ 也严格。故有 (8)，并在参数紧集上有统一余量。

最后，$G_K(aX)/g$ 在 $X=1$ 的常数与一次系数分别是
$1-m,\ (1-m)\omega$，按 (1) 的均值与 $\sum\pi_j F_j$ 一致。先由 (8) 取 $\epsilon$ 充分小，再用统一三阶余项即得所述 $\delta,c_*$，证毕。

**用途。** 与 L13k 的端部合用，余下的是对 (1) 同一分配在
$[X_-,1-\delta]\cup[1+\delta,X_+]$ 上验证 L13k (6) 或较弱的 L13j (4)；本稿没有取得这两个中间紧区的结论。
