# 非约化完全交的独立复核 XV　真实 Hodge 分支余维小于显式的 $d^{n+1}$ 界就有代数实现

**工作手证，优先请求独立核查。** 本页只用 XIV 的初等界和 W1144 至 W1147 的二层结论，不用 EGH、也不需要 XII、XIII。原始周期轨迹的概形可非约化，指定点可奇异。先取约化分支的光滑开部，其真正的切空间允许严格小于周期线性化核。

## 一　陈述

$X\subset\mathbb P^{2n+1}_{\mathbb C}$ 为光滑 $d$ 次超曲面，$n\ge2,d\ge3$，$\lambda$ 为非零原始有理 $(n,n)$ 类。取它的局部 Hodge 轨迹的一份约化不可约分支，余维 $\gamma$ 按**实际分支**计算。也可以用包含指定点的一张不可约解析子族，只要原类在其上平坦保持 Hodge 型。设
$$
 \begin{gathered}
 m=n+1,\quad s=m(d-2),\quad q=s-d,\quad
 D_j=\binom{2m-1+j}{2m-1},\\
 1\le a,\quad (m+2)a<d+m,\quad
 u=d-a,\quad t=s+d-2a .
 \end{gathered}
$$
若
$$
 \boxed{\qquad
        \gamma <
       \frac{D_qD_u}{2D_{t-a}D_{2u}}\binom{a+m}{m},
                   \qquad}
 \tag{1}
$$
则原类为有理代数类。具体到分支光滑点，能从 $I_a$ 选 $m$ 枚正则列，原类是其射影交集中被 $X$ 包含的分量原始类的有理线性组合，每个分量次数至多 $a^m$。指定奇点则用特化取回循环。

当 $a=\lfloor(d+m-1)/(m+2)\rfloor$，(1) 的右端在固定 $m$、$d\to\infty$ 时等价于
$$
     \frac{1}{2^{2m}(m+2)^m m!}
      \left(\frac{m-1}{m+1-3/(m+2)}\right)^{2m-1}d^m.
$$
系数保守。重点是 $m=n+1$ 的次数，以及只使用约化分支余维。对于小 $d$ 界可能不给出非零实例。

## 二　切空间只用真实存在的部分

在约化分支光滑点工作，取齐次方程的仿射参数域。$S$ 为 $2m$ 变量的多项式环。设 $T\subset S_d$ 为分支切空间，$L,M,I=\operatorname{Ann}L$ 沿用 W1144。已知
$$
 \nabla F\subset I,\qquad T\subseteq I_d,\qquad
           h=\dim(S/I)_d=\dim(S/I)_q\le\gamma.
$$
对 $P\in I_q$，周期 $\int_{\lambda(F')}\operatorname{Res}(P\Omega/(F')^{m-1})$ 在分支上恒零，且它在全参数域内的一阶导数为零。因此对任意两枚 $G,H\in T$，
$$
                             M(PGH)=0 .
 \tag{2}
$$
这是在分支上一张真实的二维参数芽中求导，所有曲率项由 $P\in I$ 消去。未将 $I_d$ 中的每个向量假作实切方向。

由 $d-2a>m(a-1)\ge0$，有 $t-a>s-a$。由 XIV 的 (2) 和 (1)，
$$
      \dim(S/I)_a
         \le \frac{D_{s-a}}{D_q}\gamma <\binom{a+m}{m}.
$$
故可以取 $m$ 枚 $Q_i\in I_a$ 形成正则列。记其理想为 $J$。

## 三　若有任意一项不消失，就会同时要求两种相反的秩

固定任意 $Q,Q'\in I_a$，允许相同。设
$$
         A(B)=M(QQ'B),\quad B\in S_t,\qquad
         V_Q=\{R\in S_u: QR\in T\}.
$$
$Q S_u\subseteq I_d$，所以 $V_Q$ 的余维至多 $\gamma-h$，$V_{Q'}$ 同理。由 (2)，
$$
                       A(I_q V_Q V_{Q'})=0 .
$$
在搭配 $S_{2u}\times S_q\to\mathbb C$ 中，限制第一项到 $V_Q V_{Q'}$ 后秩至多 $h$。用 XIV 的乘积不等式，全部秩满足
$$
  h_A(q)\le h+\frac{2D_{2u}}{D_u}(\gamma-h)
                 \le\frac{2D_{2u}}{D_u}\gamma .
 \tag{3}
$$
另一方面，对于任一梯度方向 $F_v$，
$$
                A(F_vB)=L\big(\partial_v(QQ'B)\big)=0
$$
因为每项都保留 $Q$ 或 $Q'$。若 $A\ne0$，其消去理想在 $d-1$ 次无基点，而且
$$
                    t=s+d-2a>s+m(a-1).
$$
XIV 的 (4) 给
$$
                 h_A(q)\ \ge\ \frac{D_q}{D_{t-a}}\binom{a+m}{m},
$$
与 (1)、(3) 矛盾。所以 $A=0$。特别 $M(J^2)=0$。这里没有用到 $M(J^2)=0$ 来构造 $A$ 的梯度消去关系，没有循环。

## 四　取得几何及回到指定点

$\delta=m(a-1)$，$a_*=a$，已有 $d>\delta+2a$，所以 W1147 把 $\lambda$ 写为指定交集内的分量原始类的有理组合。取极限回到同一解析分支的指定点可按 XIII 第三节的相对 Hilbert 概形和 Baire 论证。也可在局部紧的小球中沿一列一般点取同次循环极限；若这样做，须先固定有理系数和 Hilbert 多项式，不能把无界有理系数直接取极限。

可同时保留局部线性信息，将 (1) 换成较强的自由判法
$$
 h<\binom{a+m}{m}\frac{D_q}{D_{s-a}},
 \qquad
 h+\frac{2D_{2u}}{D_u}(\gamma-h)
                 <\binom{a+m}{m}\frac{D_q}{D_{t-a}} .
$$
当周期概形光滑约化时 $\gamma=h$，余维界去掉了 $2D_{2u}/D_u$ 这一项。

## 五　与已知渐近结果如何比较

[Otwinowska 的原稿，定理 1 及其推论](https://arxiv.org/pdf/math/0401092#page=2)允许一般环境和更广的复过滤类，并控制所获几何的总次数。这里专门讨论射影空间内的原始有理中间类，所得分量次数界 $a^m$ 较粗。新推导的量是实际分支余维为固定小常数乘 $d^{n+1}$ 时仍可取代数代表。是否已有同样幂次与量词的结果，须继续检索，不能仅凭与上述一篇相比声称优先权。
