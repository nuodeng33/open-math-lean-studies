# 02　含偶可除向量的精确霍奇指数

沿用 [01 的记号和两个假设](./01-lattice.md)。令 $B=b/m$，$b\in L$，$m\ge1$，且 $\alpha$ 在 $(L/N)\otimes\mathbb Q/\mathbb Z$ 中的精确阶为 $m$。记

$$
g=\gcd(m,\lambda_0,(b,N)),\qquad
\gamma=Q(b)+\frac{(b,u)}2 .
$$

这里 $(b,N)$ 可用任意一组基的读数，$\lambda_0$ 由 01 式 (4) 算出。结论是

$$
\boxed{\operatorname{ind}_{\rm H}(\alpha)=m^2\frac{g}{\gcd(g,\gamma)}.}
\tag{1}
$$

更具体地，整数 $a$ 给出可行的秩 $am^2$ 当且仅当 $g\mid a\gamma$。式 (1) 求的是拓扑 K 群中扭曲霍奇类的秩像正生成元。若 $\operatorname{ind}$ 表示真正的 Brauer 指数，只能直接推出 $\operatorname{ind}_{\rm H}\mid\operatorname{ind}$。证明没有把虚拓扑类提升成代数扭曲层。

采用 $e^{-B}\operatorname{ch}(x)$ 逐次为霍奇类这一约定。[Hotchkiss 的定义 5.7](https://arxiv.org/pdf/2212.10638#page=24) 及 [Belmans–Hotchkiss 的第 2.1 节](https://arxiv.org/pdf/2608.09436#page=2) 中的正号由取对偶转换，秩像不变。

## 1　先验整除和一陈余类

用 $L^\vee=L+\mathbb Z u/2$。有
$$
\gcd(m,(b,T))=1.
\tag{2}
$$
否则某素数 $p\mid m$ 下 $(b,T)\subset p\mathbb Z$。因 $T$ 本原，$b/p$ 在 $T$ 上的整读数可扩到 $L$，即 $b/p\in L^\vee+N_\mathbb Q=L+N_\mathbb Q$。这会把周期降到 $m/p$。

每个本原 $t\in T$ 在 $L$ 中可除度一。否则 $t\equiv\delta\bmod2L$，使 $(u,t)\equiv-2\bmod4$，与正交矛盾。

设 $x$ 为可行类，$r=\operatorname{rk} x$，$c=c_1(x)$，$C_j=\operatorname{ch}_j(x)$。一次条件迫 $m\mid r$，记 $r=km$。展开 $e^B$ 得
$$
c=kb+D,\quad D\in N,\quad H=D/m,\qquad
C_2=\frac{k}{2m}b^2+bH+A,\quad A\in\mathcal H_\mathbb Q.
$$
因为 $C_2-c^2/2=-c_2(x)$ 整，且 $c^2/2$ 与任意 $tz$ 的配对是整数，故对 $t\in T$ 有
$$
 (b,t)\frac{kb+D}{m}+\mu t\ \in L^\vee,\qquad
 \mu=\frac{k}m Q(b)+(b,H)+\lambda(A).
\tag{3}
$$
取本原 $0\ne t\in T\cap b^\perp$ 可知 $\mu$ 整。如此 $t$ 存在是因 $\mathrm{rk}\,T\ge2$。由 (2)、(3) 及 $kb+D\in L$，得到 $(kb+D)/m\in L^\vee$。模掉 $N_\mathbb Q$ 再用精确周期可知 $m\mid k$。因此
$$
r=am^2,\quad c=am b+D,\quad H\in L^\vee\cap N_\mathbb Q=N+\mathbb Z u/2.
$$

$m$ 奇时由 $mH\in N$ 已知 $H\in N$。若 $m$ 偶，取 $(b,t)$ 奇的 $t\in T$，用 01 的整类 $y_u(t)=(t^2-tu)/2$ 测量。记 $v=(b,t)$。式 (3) 给
$$
 \int_X C_2\, y_u(t)=\mu Q(t)+\frac{v}{2}\big(a v-a(b,u)-(H,u)\big).
$$
同样 $\int_X(c^2/2)y_u(t)$ 整，因为 $(c,t)=amv$ 偶。又 $(b,u)$ 偶，故 $(H,u)\equiv a\bmod2$。在 $H\in N+\mathbb Zu/2$ 中，$(u,u)/2$ 奇，$(N,u)$ 偶，故恰有一种余类。把奇偶情形合并得

$$
\boxed{H=n+\frac{a(1-m)}2u,\qquad n\in N,\qquad D=mH .}
\tag{4}
$$

## 2　四次修正没有多余来源

对每个 (4)，
$$
C_2-\frac{c^2}{2}=
\frac{a-a^2m^2}{2}b^2+\frac{a(1-m)}2 bu+bn-am bD+A-\frac{D^2}2.
$$
前两项之和整，因为 $a-a^2m^2\equiv a(1-m)\bmod2$ 且 $y_u(b)$ 整。故 $C_2-c^2/2$ 整等价于
$$
A=D^2/2+K,\quad K\in\mathcal H .
\tag{5}
$$
这一步用的是整四次格而非只与二次类的积配对。特别地 $\lambda(A)=Q(D)+\lambda(K)$ 整。

## 3　六次修正恰由一个同余式控制

设
$$
V=\frac{a b^3}{6m}+\frac{b^2H}{2m}+\frac{bA}{m}.
$$
六次扭曲霍奇条件是 $C_3-V$ 为有理霍奇类，等价于它在 $T$ 上读零。确实，Poincaré 对偶与 $L_\mathbb Q=N_\mathbb Q\perp T_\mathbb Q$ 将 $H^6(X,\mathbb Q)$ 中此条件识别为 $N_\mathbb Q$ 对应的对偶部分。

对 $t\in T$，取拓扑复线丛 $L_t$ 的第一陈类为 $t$。对 $x\otimes(L_t-1)$ 用拓扑指标公式，记 $v=(b,t)$，得
$$
\int_X t C_3+\frac12\int_X t^2 C_2+
Q(t)(t,c)+\frac r2Q(t)\big(Q(t)+5\big)+\frac52(t,c)\in\mathbb Z.
\tag{6}
$$
所用 Todd 项为 $c_2(X)/12$，$\int_X c_2(X)yz=30(y,z)$。直接算出
$$
\int_X t V=\frac{v}{m}\big(aQ(b)+(b,H)+Q(D)+\lambda(K)\big),\qquad
\frac12\int_X t^2 C_2=\mu Q(t)+\frac a2v^2.
$$
代入 (6) 后，$Q(t)(Q(t)+5)$ 偶，$v^2\equiv v\bmod2$，所以把 $C_3$ 取为 $V$ 时的指标余数是
$$
 \frac{v}{m}
 \left(aQ(b)+(b,H)+Q(D)+\lambda(K)+\frac{am(1+m)}2\right)
 \quad\bmod\mathbb Z .
\tag{7}
$$

半分母的贡献需要分 $m$ 在模四下的余类。首先 $(b,H)\equiv(b,n)+a(b,u)/2\bmod m$。其次令 $\epsilon_m=m/2$ 若 $4\mid m$，否则 $\epsilon_m=0$。则
$$
Q(D)+\frac{am(1+m)}2\equiv a\epsilon_m\pmod m.
\tag{8}
$$
在 $m$ 奇或 $a$ 偶时两项分别被 $m$ 整除。余下 $m=2j$、$a$ 奇时 $D=j u'$，$u'=2n+a(1-m)u\equiv\delta\bmod2L$，所以 $Q(u')$ 奇。于是 $j^2Q(u')$ 在模 $2j$ 下的余数在 $j$ 奇时为 $j$、在 $j$ 偶时为零。另一项的余数总是 $j$。例如 $m=4$ 时两项之和仍余二，不能提前略去。由 (2) 和 (7)，唯一余式为

$$
\boxed{a(\gamma+\epsilon_m)+(b,n)+\lambda(K)\equiv0\pmod m.}
\tag{9}
$$

## 4　逆向逐层构造

注意 $g\mid\epsilon_m$。只需看 $4\mid m$，此时 $g\mid\gcd(10,m)$ 及 $\gcd(10,m)\mid m/2$ 给出该断言。因此对于固定的 $n,K$ 要保留 (9) 的余数项，允许重新选择时则恰由 $g\mid a\gamma$ 判定。若满足此条件，在 (9) 中用 Bézout 等式选择 $n$ 和 $K$，具体可用 01 式 (4) 中的生成元。由 (4)、(5) 确定 $D,A$ 后，先取虚拓扑类 $x_0=r+(L_c-1)$。其二次和四次分量分别为 $c,c^2/2$。用一份低阶为零、首项为 $C_2-c^2/2$ 的 K 类修正到所需 $C_2$，称结果为 $x_1$。

这里使用 $K3^{[2]}$ 型的无挠整上同调及 Atiyah–Hirzebruch 谱序列。因奇次上同调为零，复拓扑 K 理论的谱序列在第二页退化，滤次 $2j$ 的分次商由首项 $\operatorname{ch}_j$ 同构到 $H^{2j}(X,\mathbb Z)$。整归一来自 $S^{2j}$ 上 Bott 生成元的最高陈特征为一份整生成元。可参见 [Hotchkiss 定理 5.11 的证明中使用的同一提升性质](https://arxiv.org/pdf/2212.10638#page=26)。

比较 $x_1$ 在 (6) 下的真指标和 (7) 的候选值。由 (9)，$V-\operatorname{ch}_3(x_1)$ 在 $T$ 上读整数。借 $T\subset L$ 本原性把这一整泛函扩到 $L$，再用 Poincaré 对偶得到一枚整六次类。把它作为首项提升并加给 $x_1$。此时六次差在 $T$ 上为零，八次自动为霍奇型，从而得所需秩的扭曲霍奇 K 类。

反过来，每份可行类由前三节给出 (9)。这证明 (1)。若只要求构造而不要求下界，可直接用 01 式 (3) 右边的校正类实施本节，不需 $\operatorname{End}_{\rm Hdg}(T_\mathbb Q)=\mathbb Q$。
