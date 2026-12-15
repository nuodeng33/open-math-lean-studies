# L13k-d：同一分摊覆盖负预算靶式的整个倒数半轴

**结论。** 取实 $K\ge8,\ t=K+1,\ \theta=1/t$。沿用 [L13k](L13k-scalar-budget.md) 的参数范围、任意列数及**同一组**权 (1)，不增添 $a\ge1/K$ 的限制。在 $0<X\le1$ 的整个范围有该稿 (6)：
$$
 \sum_j\pi_j F_j(X)\le G_K(aX)/g
                   -c_*(1+X)^{K-1}\left(\frac{X-1}{X+1}\right)^2,\quad c_*>0.
$$
常数取自 [L08ra](L08ra-shifted-center.md)，仍为任意固定正行比及内点净负比例紧界一致。这里 $X=x/y$ 是双谱比；证明不把 $X\mapsto1/X$ 当作交换两行，而是在**不动预算**下检验 [L13kc](L13kc-double-monotone-anchor.md) 的两个单调性。对 $X>1$，此前的等谱邻域与无穷端仍有效，但**仅有此文尚不能封闭另一半的中间区，亦未证明整个近正交下界或原题**。以下为经典推导，未 Lean。

## 1. 控制角预算的对数斜率

沿用 $G_s(x)=(1-x^s)/(1-x)$，连续取可去值。写
$$
 \begin{gathered}
 G=G_K(a),\quad b=a^K,\quad g=G+\sigma b,\quad m=\sigma b/g,
 \quad E=m(1-\sigma),\quad Z=ag,\quad
 C=1+(1-m)\omega+K m,\quad \omega=aG_K'(a)/G,\\
 \beta_0=Z/(1+Z),\quad\beta=Z/(1+Z+\epsilon),\quad H_\beta=G_t(\beta),\\
 \Omega(x)=xG_t'(x)/G_t(x),\qquad b_0=\Omega(\beta)/K .
 \end{gathered}
$$
这里 $b_0$ 是 L13kc 的角斜率，不是列权。要用的关键改进为
$$
        \frac{tm}{C-m}<\frac{b_0}{2}. \tag{1}
$$
$\epsilon\ge0$ 可一致充分小，所以只须在 $\epsilon=0$ 证明严格号。

先证对 $0<x<1$，
$$
   L(x):=\frac{x\Omega'(x)}{\Omega(x)}
          \le\min\left(\frac1{1-x},\frac{t+1}{4}\right). \tag{2}
$$
第一条由
$\Omega=x/(1-x)-t x^t/(1-x^t)$；所减项的对数导数
$t/(1-x^t)$ 不小于 $1/(1-x)$。核对第二条：置 $y=1/x=1+h>1$，
把 $(t+1)\Omega-4x\Omega'$ 清去正分母（乘
$(1-x)^2(1-x^t)^2 y^{2t+1}/x$），得
$$
 N(h)=[(t-3)h-4](y^t-1)^2+t[(3t-1)y^t+t+1]h^2 .
$$
在 $h=0$，$0$ 至 $3$ 阶导均为零，$4$ 至 $7$ 阶导依次为
$$
 \begin{aligned}
 &4t^2(t-1)(t+1),\qquad 10t^2(t-3)(t-1)(t+1),\\
 &2t^2(t-2)(t-1)(t+1)(11t-53),\\
 &14t^2(t-3)(t-2)(t-1)(t+1)(4t-19).
 \end{aligned}
$$
八阶导恒正。具体地写 $(c)_{\underline l}=c(c-1)\cdots(c-l+1)$；
$[(t-3)h-4]y^{2t}$ 的八阶导除以
$(2t)_{\underline 7} y^{2t-8}$ 是
$$
                  4+(2t+1)(t-3)h .
$$
而 $[8-2(t-3)h+t(3t-1)h^2]y^t$ 的八阶导除以
$(t)_{\underline 6} y^{t-8}$ 是
$$
 16(10t^2-t+3)+2(t+1)(23t^2+t-18)h+
                  t(t+1)(t+2)(3t-1)h^2 .
$$
其余项次数至多二。这对实 $t\ge9$ 证明 (2)，不要求 $t$ 为整数。

令 $J=G_t'(a)+K\sigma b$，有 $C-m=J/g$。考虑
$$
       \frac{Ktm}{(C-m)\Omega(\beta_0)}
         =\frac{Kt\sigma b}{J\Omega(\beta_0)} . \tag{3}
$$
固定 $a$，其对 $\log\sigma$ 的对数导数为
$$
       G_t'(a)/J-L(\beta_0)\,m/(1+Z)
          \ge t/(t+2)-m>0 .
$$
此处用了 $G_t'(a)\ge tK a^{K-1}/2\ge tKb/2$、
$m\le1/t$ 及 (2)。在 $\sigma=1$ 固定后，其对 $\log a$ 的对数导数是
$$
 \begin{aligned}
 \left(K-\frac{aG_t''(a)}{G_t'(a)}\right)\frac{G_t'(a)}J
        - L(\beta_0)\,\frac{1+\Omega(a)}{1+Z}
 &\ge\frac{t+1}{3}\frac{t}{t+2}-\frac{t+1}{4}>0 .
 \end{aligned}
$$
用了 L13kc §2 的 $aG_t''(a)/G_t'(a)\le2(K-1)/3$，
以及此时 $1+\Omega(a)\le1+aG_t(a)=1+Z$；
后者由 $G_t'(a)\le G_t(a)^2$，参看 [L13ka](L13ka-diagonal-spectral-jet.md) §2。
因此 (3) 的最大值在 $a=\sigma=1$。在此点 (1) 等价于
$\Omega(t/(1+t))>4t/(t+2)$，即
$(1+1/t)^t>2t/(t-2)$。左增右减，$t=9$ 有 $7\cdot10^9>18\cdot9^9$，
即证。

## 2. 真实特殊向量的相容权

取 $u=1/X\ge1,\ T=u^t$。沿用 [L08r](L08r-jacobi-remainder.md) 的 $f_v,\nu$，及
$$
 \begin{gathered}
 A=(C+KE+t\sigma m u-(C-E)T)/t,\quad D=tA/H,\quad M=A H_\beta/H,\quad
 P=p_*^t=1-D(1-\beta^t),\quad V=v^t=(1-D)/(1-b_0).
 \end{gathered}
$$
有 $A\le m$，因为 $A-m=[-(C-E)(T-1)+t\sigma m(u-1)]/t$
且 $T-1\ge t(u-1)$、$C-E-\sigma m=C-m>0$。
由 [L13k 勘误](L13k-erratum.md) (2′) 给出的 $H>C$、本稿 (1) 和 L13ka (3)，
$$
  D\le tm/H<\min(b_0/2,1/5),\qquad
        0<\beta\le t/(1+t),\qquad 0<b_0\le1/2 .
$$
其中第一条的 $b_0/2$ 用了 (1)。另有 $V>P$、$T\ge P$：
$V-P=V b_0-D\beta^t>0$，$V\ge1$；$D<0$ 时用
$-tA\le(C-E)(T-1)<H(T-1)$，其余情形直接。

当 $u=1$，$h=Ae-mf_u$ 恒零，L08r (6) 显然成立。
令 $u>1$。现取 $\mathbb E$ 为按 $\nu$ 的均值，令
$$
 J_0=C-E-\sigma m\,\mathbb E f_u\ge C-m,\qquad
 J_1=\frac{J_0-mM\,\mathbb E\,s f_{p_*} f_u}{1-M\mathbb E f_{p_*}}.
$$
对 L08r (7) 中的实际向量 $x$，有
$$
 \frac{x(s)}{(1-T)/t}
 = f_{p_*}(s)\,[J_1-ms f_u(s)] .\tag{4}
$$
事实上 $h/[(1-T)/t]=J_0-ms f_u$，
因 $\mathbb E f_u=t(u-1)/(T-1)$。而
$x=(I-M V_\beta)^{-1}h$，其中此处的算子
$V_\beta=ee^*+(1-\beta)S$ 与标量 $V$ 不同；
先逆对角元再作秩一求逆即得 (4)，用到
$$
         1-M\mathbb E f_{p_*}=(p_*-\beta)/(1-\beta)>0 .
$$
设 $Q=tm/J_1$。下列估计也证明 $J_1>0$：
$$
 \begin{cases}
  0<Q\le tm/(C-m)< b_0/2,&D\ge0,\\
  0<Q\le [tm/(C-m)](p_*-\beta)/(1-\beta)
         < (5/9)b_0 P,&D<0 .
 \end{cases} \tag{5}
$$
上式第一种情形，$M\ge0$ 且
$m\mathbb E\,s f_{p_*} f_u\le tm\mathbb E f_{p_*}\le J_0\mathbb E f_{p_*}$，
所以 $J_1\ge J_0$。第二种情形，$M<0$，故 $J_1$ 分子至少 $J_0$。又
$$
 \frac{p_*-\beta}{1-\beta}
     \le 1+(1+t)(p_*-1)
     \le 1+(1+1/t)(P-1)\le(10/9)P .
$$
两种情形都有 $Q<T$。

## 3. 双单调性

归一化 (4) 为
$$
 x_0=f_{p_*}\left(1-Q\,\frac{s}{t}f_u\right)>0 .
$$
因 $s f_u$ 递增，且上端 $s=t$ 时括号为 $1-Q/T$，
故 $x_0/f_{p_*}$ 不增。为证 $x_0/f_v$ 不减，写
$w=s/t$，则
$$
 \frac{x_0}{f_v}
    =\frac{1+(V-1)w}{1+(P-1)w}
       \frac{1+(T-Q-1)w}{1+(T-1)w}.
$$
其关于 $w$ 的对数导数非负，等价于在 $z=(1-w)/w\ge0$ 时
$$
            (V-P)(T+z)(T-Q+z)\ge Q(V+z)(P+z). \tag{6}
$$
令 $L=V-P,\ l=L/V$。若 $T\ge V$，则 $Q\le L$ 足够，因为
$T-Q\ge P$。若 $P\le T\le V$，只须
$$
               Q\le \frac{T^2 L}{TL+VP}
                      =\frac{T^2 l}{Tl+P}.
$$
确实这是常数项比较，且在 $T\le V$ 时右边不超过 $T L/V\le L$，故一次项与二次项也非负。

* $D\ge0$ 时 $P\le1$，有 $l=b_0-D\beta^t/V\ge(4/5)b_0$，因为
$\beta^t<2/5$、$D<b_0/2$。所以 $L>b_0/2$，且
$T^2 l/(Tl+P)\ge l/(l+1)\ge(4b_0/5)/(1+4b_0/5)>b_0/2$。
* $D<0$ 时 $l\ge b_0$，故 $L\ge b_0 P$，且
$T^2 l/(Tl+P)\ge P l/(l+1)\ge (2/3)b_0P$。

这些全由 (5) 支付，证完 (6)。所以 L13kc 的 (1) 对实际向量成立，继而 L08r (6) 对每列成立。由 L08r §3 汇总并用 L08ra (1) 的全谱严格中心差，得开头所称的同权半轴结论。这里所有改变的锚点都只发生在逐点证明中，并未更换 $H$ 或 $\pi_j,b_j,r_j$。
