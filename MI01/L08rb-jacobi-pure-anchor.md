# L08r-b：Jacobi 切线在纯 resolvent 上的严格比较

**用途。** 这是 [L08r](L08r-jacobi-remainder.md) (6) 的一个可直接使用的锚点。下面 $t>1$ 为任意实数，$K=t-1,\ \theta=1/t,\ \eta=1-\theta$，用该稿的概率测度 $\nu$ 及
$f_y(s)=[1+(y^t-1)s/t]^{-1}$。没有矩阵尺寸、谱宽及整数性假设。这只是辅助不等式；L08r (7) 通常不是单独一条 $f_v$，**不能**仅用本稿宣称完成实际谱比的切线。

## 1. 纯锚点

任取 $0<\lambda<1,\ v>0$，设 $r^t=\lambda^t+(1-\lambda^t)v^t,\ \varphi=\lambda^K$。则
$$
 \boxed{\quad
 \lambda\left|\int(1-\varphi f_r)f_v\,d\nu\right|^2
 <(r-\lambda)\int s(1-\lambda\varphi^2 f_r)f_v^2\,d\nu .
 \quad} \tag{1}
$$
这是 L08r (6) 的虚拟 $\beta=0$ 和纯向量情形，包括 $v<1$。

**一次坐标变换。** 沿用下界线的 Möbius 变元，置
$$
 s/t=\frac{w/t}{v^t(1-w/t)+w/t},\qquad B=1/v,\qquad Y=r/v.
$$
直接代密度有
$$
 f_v(s)^2\,d\nu(s)=v^{-K}d\nu(w),\quad
 \frac{1}{f_v(s)}=f_B(w),\quad
 \frac{f_r(s)}{f_v(s)}=f_Y(w),\qquad s=v^{-t} w f_B(w).
$$
于是 (1) 等价于
$$
 \lambda\left|\int (f_B-\varphi f_Y)\,d\nu\right|^2
  < (Y-\lambda B)\int s(f_B-\lambda\varphi^2 f_Y)\,d\nu .
 \tag{2}
$$
这里 $Y^t=1-\lambda^t+\lambda^t B^t$。由 L08r (1) 或直接积分，
$$
 \int f_y\,d\nu=t\,\frac{1-y}{1-y^t},
 \qquad \int s f_y\,d\nu=t^2\,\frac{D(y)}{(1-y^t)^2},
 \qquad D(y)=\eta-y+\theta y^t .
$$
同点按连续值。记 $R=Y-\lambda B>0,\ d=1-\lambda$。在 $B\ne1$ 时，将 (2) 右减左乘以 $\lambda(1-B^t)^2/t^2$，恰得
$$
 \begin{aligned}
 R\,[\lambda D(B)-D(Y)]-[\lambda(1-B)-(1-Y)]^2
 &=R\,[d-\theta\lambda(1-\lambda^K)(1-B^t)]-d^2\\
 &=R d\,[1+\theta\lambda G_K(\lambda)(B^t-1)-d/R].
 \end{aligned}\tag{3}
$$

**负幂平均。** 对 $x>0$ 写
$$
 Q(x)=\frac{d}{(1-\lambda^t+\lambda^t x)^\theta-\lambda x^\theta}
      =\frac{1}{\theta G_t(\lambda)}
       \left[\int_0^1(\lambda^t x+u(1-\lambda^t))^{-\eta}\,du\right]^{-1}.
$$
第二式是 $y^\theta$ 的一次差商。$Q^{1/\eta}$ 凹，且 $Q''<0$：令 $I$ 为所写积分，以被积函数除以 $I$ 作概率密度，写 $L=\lambda^t/(\lambda^t x+u(1-\lambda^t))$。则
$$
 \frac{(I^{-1/\eta})''}{I^{-1/\eta}}
      =-(1+\eta)\operatorname{Var}(L)<0 .
$$
因 $0<\eta<1$，$Q$ 亦有严格负二阶导数。直接算
$Q(1)=1,\ Q'(1)=\theta\lambda G_K(\lambda)$。
由此 (3) 的方括号在 $x=B^t\ne1$ 严格为正，在 $x=1$ 恰二阶零，除以 $(1-x)^2$ 后仍为严格正。因此 (1) 对全部 $v>0$ 成立。还可用更强的上界
$$
 Q(x)\le\left[1+\frac{\lambda G_K(\lambda)}K(x-1)\right]^\eta,
$$
即在 $1$ 对 $Q^{1/\eta}$ 取切线。未假定 $t$ 为整数。

## 2. 负 $A$ 侧的任意真实 $\beta$，仍取纯向量

对 $0\le\beta<1,\ D_0\le0$，置
$$
 p^t=1-D_0(1-\beta^t),\qquad
 r^t=1-D_0(1-\lambda^t),\qquad
 \varphi=[\lambda,\beta]y^t/G_t(\beta).
$$
$[\lambda,\beta]y^t$ 表示 $y\mapsto y^t$ 的差商。则 (1) 用这里的 $r,\varphi$ 和 $v=p$ 仍严格成立。特别这包括 L08r 中 $D_0=tA/H\le0$ 的**纯** $x=f_{p_*}$。

**证明。** 先用上面的变元把问题化为 (2)，这里 $B=1/p\le1$，$Y=r/p$。有
$$
 Y^t=B^t+\frac{(1-B^t)(1-\lambda^t)}{1-\beta^t}
    \ge 1-\lambda^t+\lambda^t B^t=:Y_0^t .
$$
并有 $\lambda^K\le\varphi\le1$，因为
$$
 \varphi=\frac{\int_0^1[(1-u)\beta+u\lambda]^Kdu}
               {\int_0^1[(1-u)\beta+u]^Kdu}
$$
且分子底数介于分母底数的 $\lambda$ 倍和一倍之间。

更一般地，对任意实有界函数 $h$ 和实数 $k$，设
$$
 \mathcal F(Y,\varphi)=
 (Y/\lambda-B)k^2+\int\{s(f_B-\lambda\varphi^2 f_Y)h^2
                                -2k(f_B-\varphi f_Y)h\}\,d\nu.
$$
这是关于 $\varphi$ 的凹函数，而
$$
 \partial_Y\mathcal F
   =\frac{Y^K}{\lambda}\int f_Y^2(k-\lambda\varphi s h)^2\,d\nu\ge0
$$
由 $\partial_Y f_Y=-Y^K s f_Y^2$ 和 $\int f_Y^2=Y^{-K}$ 即得。故只需在 $Y=Y_0$、$\varphi=\lambda^K,1$ 两点检查。在 $h=1$ 和 $\varphi=\lambda^K$ 时，对所有 $k$ 严格正即为第一节（配平方）。在 $\varphi=1$ 时，由 $Y_0\ge B$ 有
$$
 \mathcal F(Y_0,1)
 =\int\frac{f_B-f_{Y_0}}s(sh-k)^2\,d\nu
     +(1-\lambda)\int s f_{Y_0}h^2\,d\nu
     +(1/\lambda-1)Y_0k^2>0
$$
用于 $h=1$；等式用了 $\int(f_B-f_{Y_0})\,d\nu/s=Y_0-B$，可由 L08r 的二点差商计算。第一节在 $\varphi=\lambda^K$ 只对 $h=1$ 有断言，不能藉此把本节推广到任意有界 $h$。证毕。
