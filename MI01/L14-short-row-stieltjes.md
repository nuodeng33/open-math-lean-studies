# L14：极短行下负模型的无行比常数 Stieltjes 比较

**独立算子引理。** 这里处理 MI-01 低指数下界的一个退化参数极限，
不声称已将结论传回真实块阵。固定任意实 $K\ge2$，写
$t=K+1,\ \theta=1/t,\ \eta=K/t$。在该问题中 $p=2t/(t+1)$。
$G=G_K$ 按 $G(x)=(1-x^K)/(1-x)$ 连续定义。令
$$
 \begin{gathered}
 0<c<1,\quad z=c^t,\quad h=cG(c),\\
 e=\frac c t\big(KG(c)-cG'(c)\big),\quad
 l=h-e=\frac c t\big(G(c)+cG'(c)\big),\\
 0\le n\le2,\quad p_0=n+h,\quad R=K-tl/p_0,\quad
 p_0/(1+\varepsilon)\le s\le p_0,\quad
 \tau\ge n/(1+\varepsilon),\\
 a=\frac{p_0s^t}{(s+z)^K},\qquad
 \lambda=\frac{p_0}t\left(s-Rz-\frac{s^t}{(s+z)^K}\right),\\
 \mathscr H(j)=j^{-\eta}G(j^\theta),\qquad
 \phi(v)=\frac{p_0}s\frac1{(1+t v/a)^\theta-1}.
 \end{gathered}
$$
存在只依赖于 $K$ 的 $c_0,\varepsilon_0,\delta>0$，在
$0<c<c_0,\ 0\le\varepsilon\le\varepsilon_0$ 时有 $\lambda>0$；
对任意同阶正定阵 $J,W$ 满足 $W\succeq\tau J$，均有
$$
 \boxed{\quad
 \mathscr H(J)+ nW^{-1}-\phi(\lambda I+eJ+nW)
 \ \succeq\
 \delta\,\mathscr H(J)\left(\frac{J-zI}{J+zI}\right)^2 .
 \quad}                                                     \tag{1}
$$
无需 $J,W$ 可交换。中心 $J=W=zI$ 时左边恰为零。
特别地，不要求净负质量 $n$ 远离 $0$ 或 $1$。
这不是在紧参数上调用 [L13e](L13e-stieltjes-transfer.md) 后交换量词；
以下证明直接让 $c\downarrow0$。经典推导，未 Lean。

## 1. 带极点的 Stieltjes 表示与中心投影

记 $f(x)=((1+t x)^\theta-1)^{-1}$，$\psi(x)=f(x)-1/x$。有
$$
 \psi(x)=\frac{\sin(\pi\theta)}{\pi}
  \int_{1/t}^\infty
  \frac{(t r-1)^\theta}{|(t r-1)^\theta e^{i\pi\theta}-1|^2}
  \frac{dr}{x+r}.                                            \tag{2}
$$
在主支上对 $\psi$ 沿负轴割线使用 Cauchy 公式即可：零点极点已消，
分支端点有界，无穷端为 $O(|x|^{-\theta})$，密度是上沿虚部的负值除以 $\pi$。
特别 $\psi(0)=K/2$，$\psi$ 递减。相应写
$$
 \phi(v)=\int \frac{d\nu(r)}{v+r},\qquad
 \nu(\{0\})=A^2=\frac{p_0}s a,\qquad
 \operatorname{supp}\nu\subset\{0\}\cup[a/t,\infty).
$$
凡下文用积分范数均按此测度；不要求总质量有限。令
$$
  v_*=\lambda+(e+n)z=\frac{p_0}t
       \left(s+z-\frac{s^t}{(s+z)^K}\right),\qquad
  g(r)=\frac{z}{v_*+r}.
$$
直接代入给
$$
 \phi(v_*)=p_0/z,\quad -\phi'(v_*)=1/z^2,\qquad
              \int g^2d\nu=1 .                               \tag{3}
$$
下文 $O$ 常数只依赖 $K$，暂定 $\varepsilon\le1$。因 $p_0\gtrsim c$，
$$
 \begin{gathered}
 a\asymp p_0^2,\quad A=p_0+O(z),\quad
 \lambda=l z+O(z^2)>0,\quad v_*=p_0 z+O(z^2),\\
 l/c\longrightarrow 1/t,\quad e/c\longrightarrow K/t,\quad
 B:=A(1-n g(0))=h+O(z),\qquad
 \sigma^2:=\int_{r>0}g^2d\nu=O(z^2/p_0^2).
 \end{gathered}                                               \tag{4}
$$
末式可用 $\int_{r>0} r^{-1} d\nu=(p_0/s)\psi(0)$ 和谱端下界。
因 $1-ng(r)=(\lambda+ez+r)/(v_*+r)$，有 $0<1-ng(r)\le1$。

取任意列向量 $u$。以积分配方写
$\langle u,\phi(\lambda I+eJ+nW)u\rangle$ 为以下表达式关于向量函数 $v(r)$ 的上确界：
$$
 \int\left[2\operatorname{Re}\langle u,v\rangle
             -\langle v,((\lambda+r)I+eJ+nW)v\rangle\right]d\nu .
$$
可限于 $\int(1+r)\|v\|^2d\nu<\infty$，逐点逆取到上确界。
置 $\bar v=\int g v\,d\nu,\ v_\perp=v-g\bar v$。
减去 $n\langle u,W^{-1}u\rangle$ 后，利用
$\langle \bar v,W\bar v\rangle+\langle u,W^{-1}u\rangle\ge
 2\operatorname{Re}\langle u,\bar v\rangle$，
并仅在 $v_\perp$ 上用 $W\succeq\tau J$，得上界
$$
 \int\left[2(1-ng)\operatorname{Re}\langle u,v\rangle
 -\langle v,((\lambda+r)I+eJ)v\rangle
 - n\tau\langle v_\perp,Jv_\perp\rangle\right] d\nu.           \tag{5}
$$
现在可在 $J$ 的谱基上逐个处理。**先投影再换序**是免去交换假设的关键。

## 2. 小谱段，包括 $j/c^t$ 退化或合流

对 $J$ 的谱值 $j$，在 (5) 舍弃最后一项。对应的标量系数至多
$$
 D(j)=\int\frac{(1-ng(r))^2}{\lambda+r+e j}\,d\nu(r)
      =\frac{B^2}{\lambda+e j}+D_{\rm reg}(j),
       \qquad 0\le D_{\rm reg}(j)\lesssim1 .
$$
由 (3)，有 $D(z)=h/z=\mathscr H(z)$ 和 $D'(z)=-e/z^2=\mathscr H'(z)$。
若 $j=z y$、$y$ 在 $(0,\infty)$ 的紧区间，则一致至二阶导有
$$
 c^K\mathscr H(zy)\longrightarrow y^{-\eta},\qquad
 c^K D(zy)\longrightarrow \frac{t}{1+K y}.
$$
确实极点由 (4)；正谱部分对 $y$ 每次微分至多多出固定倍 $ez/a=o(1)$。
由加权算几不等式，第一极限严格大于第二个，除非 $y=1$；
在 $1$ 处差的二阶导为 $\eta(1-\eta)>0$。
两函数对每个参数已同值同导，故该紧区间内有
$$
               \mathscr H(j)-D(j)\gtrsim
               \mathscr H(j)((j-z)/(j+z))^2 .                \tag{6}
$$
对 $0<j\le1$，由 (4) 另有
$$
 D(j)/\mathscr H(j)\lesssim
          (j/z)^\eta/(1+j/z)+j^\eta .
$$
故可先取足够小的固定 $j_0>0$，再取足够大的固定 $M$，
使 $j\le j_0$ 而 $j/z\notin[M^{-1},M]$ 时该比值至多 $1/2$。
与 (6) 一起处理了整个 $j\le j_0$。这里各选择可对 $\varepsilon\le1$ 一致。

## 3. 大谱段：只给非极点的正交余量收费

将 $L^2(\nu)$ 分成极点和其余部分，分别写
$v=(v_0,v_+)$、$g=(g_0,g_+)$，其中极点坐标含因子 $A$。
给定充分小的固定 $\xi>0$，由 (4) 取 $c$ 小使 $\sigma^2\le\xi/2$，则
$$
 \|v_\perp\|^2=\|v\|^2-|\langle g,v\rangle|^2
       \ge (1-2\xi)\|v_+\|^2-C_\xi\sigma^2|v_0|^2 .
$$
这是展开平方并对交叉项用 Young。只需用 $\tau$ 的下界，故在 (5)
可先改取 $\tau=n/(1+\varepsilon)$。由 $n\tau\sigma^2=O(z^2)=o(e)$，
再取 $c$ 小，极点坐标的净 $j$ 系数不小于 $e/2$。
故 (5) 对谱值 $j\ge j_0$ 的系数至多
$$
 \frac{B^2}{\lambda+ej/2}
 + \frac{p_0}s\,\psi\left(
       \frac{e+(1-2\xi)n^2/(1+\varepsilon)}{a}\,j\right).
                                                               \tag{7}
$$
第一项除以 $\mathscr H(j)$ 一致为 $O_{j_0}(c)$，因为
$j\mathscr H(j)$ 在此区间有正下界。

对于第二项，先证明
$$
                \sup_{j\ge j_0}\frac{\psi(j)}{\mathscr H(j)}<1 .
                                                               \tag{8}
$$
无穷端极限为 $t^{-\theta}<1$。写 $r=j^\theta$，点态严格比较等价于
$(1+r^t/G_t(r))^t<1+t r^t$，其中 $G_t(r)=(1-r^t)/(1-r)$。
若 $r\ge1$，则 $1+r^t/G_t(r)=r+1/G_t(r)\le r(1+1/t)$，
使用 $(1+1/t)^t<\exp(1)<t$ 即可。
若 $0<r\le1$，置 $b=r^t/G_t(r)$。由
$G_t(r)\ge t r^K$ 得 $tb\le r$。于是
$(1+b)^t-1\le tb\,\exp(tb)\le tb\,\exp(r)<tb G_t(r)$：
最后一步用 $\exp(r)\le1+r+(\exp(1)-2)r^2<1+r+r^2\le G_t(r)$。
由连续性得 (8)。

最后 $a\le p_0^2$，且
$(e+n^2)/p_0^2\ge1-O(c)$ 一致成立：当 $n\le K/(4t)$，
$e-2nh-h^2>0$；反之用 $n$ 的正下界。
故 (7) 的 $\psi$ 自变量至少为 $(1-O(c+\xi+\varepsilon))j$。
按 (2)，$\psi((1-u)j)\le\psi(j)/(1-u)$ 对 $0\le u<1$ 成立。
由 (8) 先取 $\xi,\varepsilon_0$ 小，再使 $c_0$ 足够小，
(7) 即不超过 $(1-\delta)\mathscr H(j)$。结合 (6) 逐谱求和得 (1)。

**范围说明。** (1) 是归一化双谱 Schur 比较。
从它恢复短行任意尺寸的真实下界还需处理主形状的变化、
左右谱权、退化中心的精确一次消项及另一符号分支，不能仅用 (1) 推出。
