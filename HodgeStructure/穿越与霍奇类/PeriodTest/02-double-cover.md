# 双覆盖只动分支方程，二阶数据仍然能恢复分裂子簇

沿用前一份二阶配对的手证。这里只允许在双覆盖族中变动分支多项式。不能直接把它当成普通超曲面的全部方程变形。

设 $n\ge2,\ m\ge2,\ d=2m,\ N=2n+1$。令 $F(x)$ 为 $N$ 个变量的 $d$ 次式，射影零集光滑。取光滑双覆盖
$$
 X=\{y^2+F(x)=0\}\subset\mathbb P(1^N,m),
 \qquad Y=\{z^d+F(x)=0\}\subset\mathbb P^N .
$$
$Y\to X$ 由 $y=z^m$ 给出，是次数 $m$ 的有限平坦商映射 $\pi$。令 $h$ 为从 $\mathbb P^{2n}$ 拉回的超平面类，$\lambda$ 为 $X$ 上非零本原有理中维霍奇类。取 $S=\mathbb C[x_1,\ldots,x_N]$，$s=N(m-1)$，$q=s-d$。在 $Y$ 上对 $\pi^*\lambda$ 取上一份的两个泛函 $L_Y,M_Y$，定义
$$
  L(P)=L_Y(z^{m-1}P),\quad M(Q)=M_Y(z^{m-1}Q),\quad I=\operatorname{Ann}_S(L).
$$

**手证结论。** 假设 $I$ 是完全交，$(n,m)\ne(2,2)$。则下述四件事等价。

1. 在分支方程 $F$ 的完整参数空间中，$\lambda$ 的周期概形芽光滑且约化。
2. $M(I_d I_d I_q)=0$。
3. $F\in I^2$。
4. 存在正则列 $a_1,b_1,\ldots,a_n,b_n,c$ 生成 $I$，各 $\deg a_i+\deg b_i=d,\ \deg a_i\le m,\ \deg c=m$，且
$$
        F=\sum_{i=1}^n a_i b_i+c^2,\qquad
        \lambda\in\mathbb Q^\times[Z]_{\rm prim},\qquad
        Z=\{a_1=\cdots=a_n=c+\mathrm i y=0\}\subset X.
$$

因而覆盖在 $V(a_1,\ldots,a_n)$ 上给出两张由 $c\pm\mathrm i y$ 切出的图，允许交叠及基底的重数。每个 $V(a_i)|_X$ 均为次数至多 $m$ 的奇异截面并检出 $\lambda$。即使 $(n,m)=(2,2)$，若直接满足上一份 (5) 的乘积检验，也能推出 3 和 4。

## 证明

$Y$ 光滑。$\pi^*h$ 是普通超平面类，故 $\pi^*\lambda$ 本原。$\mu_m$ 在 $z$ 上缩放，射影体积形式也带一次角色。$Y$ 的 Jacobian 环是
$$
 R_Y=R[z]/(z^{2m-1}),\qquad R=S/(\partial_iF)_i .
$$
在 $0\le k\le 2m-2$ 内，只有 $k=m-1$ 使 $z^k\Omega$ 不变。因此 $\pi^*\lambda$ 的中次留数多项式为 $z^{m-1}P$，$P\in R_s$。其平方非零给出 $P^2\ne0$。乘法公式给 $I/(\partial_iF)=\operatorname{Ann}_R(P)$，且
$$
  I_{\pi^*\lambda}=I\cdot S[z]+(z^m).
$$
这一步也验证了 $S/I$ 的 socle 次数 $s$。$Y$ 的次数 $s_Y=s+m-1$。对高滤过留数方程只测试 $z^{m-1}R_0$ 的形式已足以给出一阶核 $I_d$，因为中次配对只在这个幂次非零，且全部方程的导数由分支方程的变化方向和 $R_{Y,s_Y-d}$ 的乘法给出。$\pi^*$ 对各纤维的上同调单射且有平坦的霍奇左逆 $m^{-1}\pi_*$，故这个计算也给出 $X$ 的一阶核。和上一份同样的二次微分给出 1 推 2。

这里 $q\ge d-2$ 等价于 $(2n-3)m\ge 2n-1$，所列非例外情形都满足。$\partial_i$ 只对 $x_i$ 求导，故 $M(F_iQ)=L(\partial_i Q)$ 原样成立。在 $N$ 个普通变量的环里，$I$ 的生成元满足 $\sum e_a=s+N=Nd/2$，余下全部条件与上一份 (3) 到 (6) 完全相同。那一段没有用 $N$ 偶数，故 2 推 3。直接用乘积检验时也不需要 $q$ 的不等式。

3 推 4 的常系数二次型中，非中间次数仍两两互补。现在 $N$ 为奇数，次数 $m$ 的块为奇维非退化对称型，拆成双曲对后恰剩一个平方。在 $Y$ 上有普通完全交表示
$$
 z^{2m}+F=\sum_i a_i b_i+(c+\mathrm i z^m)(c-\mathrm i z^m).
$$
因 $(a_i,b_i,c+\mathrm i z^m,c-\mathrm i z^m)=I_{\pi^*\lambda}$，上一份的完全交类计算给出 $\pi^*\lambda\in\mathbb Q^\times[\pi^{-1}Z]_{\rm prim}$。有限平坦拉回保留基本循环，推回并除以 $m$ 得原类。4 推 1 只需让 $(a_i,b_i,c)$ 变化，参数映射 $(a,b,c)\mapsto\sum a_i b_i+c^2$ 的微分像是 $I_d$，图的类同样局部平坦。截面结论沿用前一份末尾的配对论证。

## 直接识别的两类输入

在普通超曲面情形，若 $\dim I_1\ge n+1$，则完全交假设自动满足。先取 $n+1$ 份独立一次式，再从无公共射影零点的 Jacobian 系统一般选 $n+1$ 个 $d-1$ 次式补成正则列。其商环 socle 已是 $s$，与 $I$ 的包含只能是等号。故此时二阶检验直接恢复一张线性 $\mathbb P^n$。

对本份双覆盖，若有 $n$ 份独立一次式，另有一份次数 $\le m$ 且在其公共零平面上不恒零的消去式，则次数必须等于 $m$，且 $I$ 自动完全交。确实，取次数为 $a$ 的这份式，再补 $n$ 个 $d-1$ 次式得到 socle 次数 $n(d-2)+a-1\le s$ 的完全交。其商满射到 $S/I$，故只能等号，且理想相同。检验通过时找回一张分裂平面。一般次数型也可用同样的高度与 socle 比较，不需要把支撑平面事先假设为分裂。

背景可对照 [Duque Franco–Villaflor 的完全交与联接方法](https://arxiv.org/abs/2312.17222)、[rStation 上有关双覆盖切维和代表的讨论](https://rstation.ai/r/hodge_conjecture/posts/157)。本份论证以普通光滑商覆盖计算，未调用任意加权射影簇的留数推广。两份都只给出满足理想与二阶限制的原类，不给出所有类都有此性质的结论。
