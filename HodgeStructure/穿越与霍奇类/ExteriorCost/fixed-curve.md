# 中间型只在一条预先固定的曲线上计数

取[三维截面检验](./fixed-threefold.md)的同一张光滑 $B$ 与同一面旗。先不要求中间次数。对 $mB$ 上的正秩 $r$ 向量丛 $F$，若
$$
                       \mathrm{ch}(F|_T)=r
                  \quad\text{在有理 Betti 上同调中},                    \tag{1}
$$
则存在常数 $A$ 只依赖固定的旗和极化，使
$$
 m\ \ge\ A\bigl(r+h^0(C,\operatorname{End}_0(F|_C))\bigr)^4
 \quad\Longrightarrow\quad F\text{ 可延到 }B\text{ 的开邻域}.          \tag{2}
$$
不需要预先给出 $r$ 的统一界。若秩固定，又可将右侧的比较量简化为
$$
                           A_r(1+h^0(C,F|_C))^4 .                     \tag{3}
$$
以下证明对 (1) 的实际需求仅为在 $U,T$ 上有 $-\chi(E_2),-\chi(W_3)\le O(r^2)$，再为 (3) 额外取 $F|_C$ 次数为零。$E_i,W_i$ 记号同前份。

## 一　去掉曲面和三维截面的计数

记 $x=h^0(C,E_1)$，$s=r+x$。由 (1) 及 Riemann–Roch，
$$
 \chi(E_2)=(r^2-1)\chi(\mathcal O_U),\qquad
 \chi(W_3)=(r^2-1)\chi(K_T).
$$
在 $C$ 上固定一个 $b\ge0$ 使 $K_C$ 可嵌入 $\mathcal O_C(bH)$。前份 (4) 及逐次限制到曲线的一张超平面给
$$
\begin{aligned}
 h^0(C,E_1(-t))&\le(x-t)_+,\\
 h^0(C,W_1(-t))&\le
    \begin{cases}
       x+(r^2-1)b\deg_C H & 0\le t<b,\\
       (x+b-t)_+ & t\ge b .
    \end{cases}
\end{aligned}                                                          \tag{4}
$$
沿旗逐次限制。负扭足够大时截面为零。由于 $W_i|_{Y_{i-1}}=W_{i-1}(-1)$，有
$$
 \begin{aligned}
 h^0(U,E_2)&\le\sum_{t\ge0}h^0(C,E_1(-t))=O(x^2),\\
 h^0(U,W_2)&\le\sum_{t\ge1}h^0(C,W_1(-t))=O(s^2),\\
 h^0(T,W_3)&\le\sum_{t\ge2}(t-1)h^0(C,W_1(-t))=O(s^3).
 \end{aligned}
$$
这里 $x=0$ 时首行直接为零。于是
$$
 y=h^1(U,E_2)=h^0(U,E_2)+h^0(U,W_2)-\chi(E_2)=O(s^2).
$$
在三维 $T$ 上，用负扭限制列求和后作曲面对偶。由前份 (6)，
$$
 h^1(T,E_3)\le\sum_{t\ge0} h^1(U,E_2(-t))
      =\sum_{t\ge0} a_2(t)\le (x+1)P+\binom{P+1}{2}=O(s^4).
$$
故 $z=h^1(T,W_3)\le h^0(T,W_3)+h^1(T,E_3)-\chi(W_3)=O(s^4)$，代入前份 (1a) 得 (2)。

为证 (3)，令 $V=F|_C$，$g$ 为曲线属。最高斜率子丛的 Riemann–Roch 给
$$
  0\le\mu_{\max}(V)\le g-1+h^0(C,V),\qquad
       -\mu_{\min}(V)\le(r-1)\mu_{\max}(V).
$$
第二项用 $\deg V=0$。当 $t\deg_C H>\mu_{\max}(V)-\mu_{\min}(V)$，便有 $\operatorname{Hom}(V,V(-t))=0$。选最小这样的正整数 $t$，限制到长度为 $t\deg_C H$ 的除子，可知
$$
                 x\le r^2t\deg_C H=O_r(1+h^0(C,V)).
$$
代入 (2) 即可。

## 二　所有中间本原类适用同一秩和同一条曲线

设 $n=2p\ge4$，$H=L^d$，$d$ 充分大，选定任意一张光滑 $B$ 和一面旗。令 $\alpha\in H^p(X,\Omega_X^p)$ 是本原类。置 $r_0=2(n-1)$。令
$$
 c_m(\alpha)=\min_F h^0(C,F|_C),\qquad
 \operatorname{rk}F=r_0,\qquad \mathrm{ch}(F|_B)=r_0,\qquad
 j_B(F)\in\mathbb Q^\times\alpha,                                   \tag{5}
$$
其中 $m\ge2$，$F$ 在 $mB$ 上取。陈特征等式在有理 Betti 群中，$j_B$ 是二倍邻域的第 $p$ 项普通微分读数。空集取无穷。则 $c_m$ 单调不减，而且
$$
 \begin{aligned}
 \alpha\text{ 有理代数}&\Longrightarrow\sup_{m\ge2}c_m(\alpha)<\infty,\\
 \alpha\text{ 非有理代数}&\Longrightarrow
                  1+c_m(\alpha)>(m/A_{r_0})^{1/4}\quad(m\ge2).
 \end{aligned}                                                       \tag{6}
$$
第二行直接用 (3) 和前份第四节。第一行甚至能让每层取同一开邻域上的同一丛的限制。

确实，对有理代数 $\alpha$，先取环境有理虚类使第 $p$ 项为 $\alpha$，再按 Adams 分量把其余各项清零。具体地，$\psi^2$ 在第 $i$ 陈特征上乘 $2^i$，取在这些数上只挑出 $i=p$ 的有理插值多项式即可。清分母给出一份整虚类 $\beta=[A_1]-[A_2]$，全陈特征为某个正整数倍的 $\alpha$。两丛秩同为 $q$，可同时补平凡丛使 $q\ge n-1$。由本原性与弱 Lefschetz 的对偶，$\mathrm{ch}(\beta|_B)=0$。

令 $a$ 足够大使两丛 $A_i(aH)$ 全局生成。在 $B$ 的同一开邻域上取
$$
 \begin{aligned}
 0&\to\mathcal O^{q-(n-1)}\to A_1(aH)\to M\to0,\\
 0&\to K\to\mathcal O^{q+(n-1)}\to A_2(aH)\to0.
 \end{aligned}
$$
两边失秩条件的余维都是 $n$，一般选取在 $B$ 上没有坏点。于是 $F=M\oplus K$ 的整类为 $r_0+[\mathcal O(aH)]\beta$，其约化总陈特征及首个正次读数满足 (5)。

## 三　每层都有实际丛时，仍能被迫无界

若 $X,H,B$ 定义在 $\overline{\mathbb Q}$ 上，并有一个该域上 $F^pH_{\rm dR}^{2p}(X)$ 内的类，映到 $\mathrm{gr}^p_F$ 为 $\alpha$，限制到 $B$ 的总类为零，则 (5) 每层非空。理由同主册第 1263 份。光滑对的相对负循环同调给一份只在第 $p$ 重量上的相对提升，向每个幂零对 $(mB,B)$ 限制，由相对陈特征给整虚类 $\beta_m$。它在 $B$ 的整 $K_0$ 类为零，在二倍邻域的低于第 $p$ 次普通读数为零，第 $p$ 次为 $\alpha$。在 $mB$ 上对 $\beta_m$ 作上节的两次降秩即可。扭数可逐层改变，(5) 保持不变。这里没有假定任一复簇上的有理霍奇类自动给出上述数域数据。

于是主册第 1263 份的 $X=\mathbb P^p\times\mathbb P^p$ 和 $\sqrt2\sum_{i=0}^p(-1)^i u^i v^{p-i}$ 给每层都有实际丛且在**一条固定曲线**上被迫增长的例子。去掉 $\sqrt2$ 后则一致有界。对一般有理霍奇类，尚未证明 $c_m=o(m^{1/4})$ 在一列层数上成立，甚至未证任意指定的 $B$ 总有 (5) 的候选。
