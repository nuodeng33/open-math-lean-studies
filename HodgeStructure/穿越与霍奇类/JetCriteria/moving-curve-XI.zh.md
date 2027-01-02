# 移动曲线十一　临界可积联络的两份弱标架

本页是局部分析手证。记 $m=2n\ge6$ 为实维数，在复坐标球上用欧氏度量。令 $A$ 为矩阵值 $(0,1)$ 形式，满足
$$
                 A\in L^m,\qquad \bar\partial A+A\wedge A=0             \tag{1}
$$
按分布解释。给任一固定充分大的整数 $N$，置 $s=Nm/(N+1)$，故 $s<m$ 且 $s^*=Nm$。

**断言。** 在任一点的某个小球上，有矩阵 $G,G^{-1}\in W^{1,s}\subset L^{Nm}$，几乎处处互逆，且
$$
                         \bar\partial G+AG=0 .                          \tag{2}
$$
这里没有要求 $G$ 连续或有界。证明关键是在普通正向方程外，再对对偶求一份小解。为使余下各乘积都有余量，下文可固定 $N=4n$。

## 一　带余项的方程

先取足够小的球，缩放到单位球，令 $\|A\|_{L^m}\le\epsilon$。这是临界缩放，由积分绝对连续性可做到。求 $g=1+u$，$u\in W^{1,s}_0$，使
$$
                     R=\bar\partial g+Ag,\quad
                             \bar\partial^*R=0 .                        \tag{3}
$$
确实 $\bar\partial^*\bar\partial$ 是常数倍 Dirichlet 拉普拉斯，从 $W^{1,s}_0$ 到 $W^{-1,s}$ 可逆。因
$\|Au\|_s\le\|A\|_m\|u\|_{Nm}\le C\epsilon\|u\|_{W^{1,s}}$，故小扰动可逆，且

$$
       \|u\|_{W^{1,s}}+\|R\|_{s}\le C\epsilon,\qquad
               \bar\partial R=-A\wedge R.
$$
末式由 (1) 和乘法法则。可先在内域用光滑近似 $g_j\to g$ 于 $W^{1,s}$，对 $(\bar\partial A)g_j$ 用 $L^{m/2}\cdot L^{Nm}$，对 $A\wedge\bar\partial g_j$ 用 $L^m\cdot L^s$，两者相同指数，故成立。

对 $-A^{\mathrm t}$ 作同样求解，再转置成行，得到 $h$ 及
$$
             S=\bar\partial h-hA,\qquad
        \|h-1\|_{W^{1,s}}+\|S\|_s\le C\epsilon .
$$
$S$ 满足相应的对偶余项式。不能只由 $g-1$ 的上述小量推出 $g$ 处处可逆。

## 二　余项在内球可提到 $L^{Nm}$

令 $\mathcal D=\bar\partial+\bar\partial^*$ 作用于全部 $(0,\bullet)$ 形式。取紧支截断 $\chi$，在小内球恒一。在欧氏全空间上，以 $\mathcal K$ 表 $\mathcal D$ 的基本解卷积。因其平方是常数倍普通拉普拉斯，核为 $O(|x|^{1-m})$；由分数积分不等式有
$$
               \mathcal K:L^a\to L^{ma/(m-a)}\quad(1<a<m).
$$
把 $A$ 在球外以零延拓，$v=\chi R$ 有
$$
          v=-\mathcal K(A\wedge v)+
                         \mathcal K([\mathcal D,\chi]R)                 \tag{4}
$$
作为 $L^s$ 恒等式。确实对紧支分布有 $\mathcal K\mathcal D v=v$。

(4) 右边首算子在 $L^s$ 与 $L^{Nm}$ 上都为 $O(\epsilon)$。在任一 $L^t$ 上只用 $1/a=1/t+1/m$，所需 $a$ 均大于一。第二项在两空间都为 $O(\epsilon)$，因为输入为紧支 $L^s$，$s^*=Nm$。同一 Neumann 级数在两个范数下收敛，分布极限相同，故在内球
$$
                             \|R\|_{Nm}+\|S\|_{Nm}\le C\epsilon .
$$

## 三　先使乘积可逆

在更小球，
$$
     \bar\partial(hg-1)=Sg+hR,\qquad
     \|hg-1\|_{L^{Nm/2}}+\|Sg+hR\|_{L^{Nm/2}}\le C\epsilon .
$$
$\bar\partial$ 在函数上椭圆，故内域 $hg-1$ 的 $W^{1,Nm/2}$ 范数亦为 $O(\epsilon)$。因 $Nm/2>m$，乘积有连续代表且一致近一。故 $g$ 几乎处处可逆，
$$
                          g^{-1}=(hg)^{-1}h\in W^{1,s}.
$$
这里对 $(hg)^{-1}$ 用 $W^{1,Nm/2}$，对 $h$ 用 $W^{1,s}\subset L^{Nm}$，因 $3/(Nm)\le1/s$ 而足够。两逆矩阵还有一致的 $L^{Nm}$ 界。

此时
$$
                         B=g^{-1}R\in L^{Nm/2}
$$
满足 $\bar\partial B+B\wedge B=0$。对 $g^{-1}g=1$ 作弱微分得 $d g^{-1}=-g^{-1}(dg)g^{-1}$ 几乎处处。将其代入 $\bar\partial(g^{-1}R)$，再用第一节的 $\bar\partial R$ 即得。

上述弱乘积也可先逼近 $g^{-1}$，此时 $\bar\partial R=-A\wedge R\in L^s$，各项均在 $L^1_{\rm loc}$ 中收敛。

## 四　消去提升后的余项

记 $p=Nm/2>m$。对 $B\in L^p$ 在更小的球缩放后可令范数任意小。现在用连续可逆的复标架 $g_1=1+v$，$v\in W^{1,p}_0$。求
$$
                 \bar\partial^* B_1=0,\qquad
          B_1=g_1^{-1}\bar\partial g_1+g_1^{-1}B g_1 .
$$
映射从 $L^p\times W^{1,p}_0$ 在原点附近光滑到 $W^{-1,p}$，关于 $v$ 的偏导是 Dirichlet 拉普拉斯的非零倍。由隐函数定理有解。弱可积性给 $\mathcal D B_1=-B_1\wedge B_1$，故内域 $B_1\in W^{1,p/2}$。$p/2>m$，继续椭圆提升得光滑。最后用光滑可积联络的局部全纯标架 $g_2$，取 $G=g g_1 g_2$。两向乘积均在 $W^{1,s}$，且 (2) 成立。

以上只使用局部弱微分、欧氏椭圆内估计、Dirichlet 常系数求解及分数积分。没有在临界的 $W^{1,m}$ 上使用到连续函数的错误嵌入。
