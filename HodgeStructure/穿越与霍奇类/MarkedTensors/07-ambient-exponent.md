# 一张总极化截面的开补最多保留多少整挠

设 $m\ge2$，$S$ 是带原始丰沛极化 $h^2=2d$ 的复 K3 曲面。在 $X=S^m$ 上设 $H=\sum h_i$，假定 $|H|$ 有光滑成员 $Y$，取 $U=X\setminus Y$。本篇不要求皮卡数一或特殊正交霍奇群。则
$$
 \boxed{\qquad
 \exp H^{2m}(U,\mathbb Z)_{\rm tors}=
       \operatorname{lcm}_{2\le q\le m}\left(d^{q-1}q(q-1)\right).
 \qquad}                                                          \tag{1}
$$
这是整上同调本身的指数，和[指定行列式在模代数商中的阶](./04-two-quotients.md)不同。

## 一　一层带权布尔格

由第 83 份的标记，$h=e+d f$，$e,f$ 是双曲基，伴随二十维偶幺模格 $W$。弱 Lefschetz 与 Gysin 给出
$$
 \operatorname{tors} H^{2m}(U,\mathbb Z)
   =\operatorname{tors}\operatorname{coker}
      \big(H:H^{2m-2}(X,\mathbb Z)\longrightarrow H^{2m}(X,\mathbb Z)\big).
$$
理由是尾部 $H^{2m-1}(Y,\mathbb Z)$ 无挠，见[上一组的第四节](./04-two-quotients.md)。乘 $h$ 在 $W$ 上为零，另四个基元 $1,e,f,p$ 是
$\mathbb Z[x,y]/(x^2,y^2)$ 的乘法表，$e=x,f=y,p=xy$。现在把上同调次数减半。固定其中 $m-q$ 个槽使用 $W$ 及其具体基向量。其它 $q$ 个槽给一个独立直和块
$$
 B_{q-1}\overset{L}{\longrightarrow} B_q,\qquad
 B=\mathbb Z[x_1,\ldots,x_q,y_1,\ldots,y_q]/(x_i^2,y_i^2),\qquad
 L=\sum_i x_i+d\sum_i y_i .
$$
$q=0$ 时源为零，$q=1$ 时唯一一列本原。对每个 $q\ge2$，这一块的余核挠指数恰为
$$
 E_q=\operatorname{lcm}_{1\le k\le q-1}\left(d^k k\binom q k\right).
 \tag{2}
$$

## 二　不用除过头的左逆

把变量看成 $2q$ 个标号。对每个子集 $I$ 以 $b(I)$ 计其中 $y$ 的个数。以平方自由单项式为基，写 $La=v$。固定一个 $q-1$ 元子集 $A$，在它以外挑一枚 $y$ 丢掉，其余的 $2q-1$ 个标号记为 $P$。则
$$
   a_A=
      \sum_{\substack{J\subset P\\ |J|=q}}
          \frac{(-1)^{k-1}}{k\binom q k}\,
                d^{b(A)-b(J)} v_J,\qquad k=|J\setminus A| .
 \tag{3}
$$
先证全一权重。对 $A$ 自身有 $q$ 份 $1/q$。对 $A'$ 满足 $|A'\setminus A|=k\ge1$，若 $A'\subset P$，它有 $k$ 种添法使距离仍为 $k$，另有 $q-k$ 种添法使距离为 $k+1$。而
$$
  k\frac{(-1)^{k-1}}{k\binom qk}
  +(q-k)\frac{(-1)^k}{(k+1)\binom q{k+1}}=0 .
$$
若 $A'\not\subset P$ 则没有贡献。改成带权只需按 $d^{b(I)}$ 作对角共轭。由此得到 (3) 及有理单射。

对 $k<q$，$b(J)-b(A)\le k$。对 $k=q$，因已经丢掉一枚 $y$，至多为 $q-1$，分母整除 $d^{q-1}q(q-1)$。所以 $v$ 整时，全部 $a_A$ 的分母均整除 (2)。有理单射保证这些分母正好控制余核的挠，见下一节。

## 三　各阶最外一份分母与较小块的嵌入

固定 $1\le k\le q-1$。选 $q-k$ 枚 $x$ 的集合 $D$，写 $x_D=\prod_{i\in D} x_i$。用 $s_k(y)$ 表所有 $k$ 枚 $y$ 的平方自由单项式之和。取一个整目标
$$
       v=x_D s_k(y)-(-d)^{q-k} y_1\cdots y_q .                    \tag{4}
$$
在 $B_\mathbb Q/(L)$ 中，$d^k s_k(y)=(-1)^k s_k(x)$，因为 $\big(\sum x_i\big)^k=k!s_k(x)$。乘 $x_D$ 后只剩全 $x$ 乘积，再由同一恒等式的 $q$ 次得 (4) 为零。因此 (4) 在 $L$ 的有理像内。

在 (3) 中让 $A$ 是含 $D$ 的任意 $q-1$ 枚 $x$，照常丢掉一枚 $y$。全 $y$ 那一项完全不见，其余非零行全都有 $b(J)=k$ 且 $|J\setminus A|=k$，共 $\binom{q-1}{k}$ 行。所以这次读到的是
$$
             a_A=\frac{(-1)^{k-1}(q-k)}{q k\,d^k}.               \tag{5}
$$
这个读数一般还没有达到 (2) 的第 $k$ 份。对 $k=q-1$，却恰为
$\pm 1/(q(q-1)d^{q-1})$。由单射知，余核里 (4) 的阶是其有理原像全部坐标分母的公倍数，因而必被 $q(q-1)d^{q-1}$ 整除。

若 $2\le j<q$，把第 $j$ 块的一份整目标及其唯一有理原像，同时乘
$$
                 \prod_{l=j+1}^q (x_l-dy_l).
$$
每对新变量满足 $(x_l+dy_l)(x_l-dy_l)=0$，因此确实得到第 $q$ 块的一份整目标和有理原像。取新变量全为 $x_l$ 的系数可读回旧原像的每一个坐标，故保留全部旧分母。第 $q$ 块的挠指数至少含有每个 $d^{j-1}j(j-1)$。

## 四　每个直和块的精确指数

对任意素数 $\ell$，
$$
       v_\ell\!\left(k\binom qk\right)
                  \le \max_{k\le i\le q}v_\ell(i).
$$
因为左端比较 $k,k+1,\ldots,q$ 的乘积和 $(q-k)!$。逐个 $\ell^a$ 数倍数，长度 $q-k+1$ 的闭区间至多比 $(q-k)!$ 多出一个倍数，并且当区间没有相应倍数时没有正贡献。选定获得右端的 $i$，若 $i=k$ 取 $j=k+1$，否则取 $j=i$。就有 $2\le j\le q$ 且
$$
        v_\ell\!\left(d^k k\binom qk\right)
                    \le v_\ell\big(d^{j-1}j(j-1)\big).
$$
因此 (2) 的每份上界都整除 $\operatorname{lcm}_{2\le j\le q} d^{j-1}j(j-1)$。第三节的整目标和嵌入给出了这个最小公倍数的全部必要下界，故 (2) 是精确值并等于这个最小公倍数。最后取 $q=m$ 即得 (1)。

## 五　例子

当 $m=21,d=1$ 时，指数为 $232\,792\,560$，二主部分指数为 $16$。当 $m=21$ 且 $2\mid d$，二主指数为 $2^{20v_2(d)+2}$。例如 $d=2$ 时达到 $2^{22}$。这两个公式直接在 $2\le j\le21$ 上比较。它们控制整上同调中任意一个挠修正，不说明特定的三面输入必需这么高的模数。
