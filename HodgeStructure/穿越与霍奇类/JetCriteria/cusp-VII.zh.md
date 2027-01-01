# 尖点整核（七）取最长块与取余核交换时，误差受数值等价的缺口控制

**工作手证，待复核。** 沿 [V](./cusp-V.zh.md)、[VI](./cusp-VI.zh.md)。记 $Y=Y_\mathbb C$ 于上同调公式中，$m=\dim Y=n+s$。写
$$
 H^p_{\rm Hdg}(Z)=H^{2p}(Z,\mathbb Q)\cap H^{p,p}(Z),\qquad
 \mathscr H^p(Z)=H^p_{\rm Hdg}(Z)/A^p(Z).
$$
以下均在有理系数上。记 $R^j(Z)\subset A^j(Z)$ 为与 $A^{\dim Z-j}(Z)$ 交数全零的方向，$r_j(Z)=\dim R^j(Z)$。这只问数值零的代数循环可能保留下多少有理上同调方向。并未假定这一数为零。

## 一　两个取法之差的精确式

设
$$
     D_p= i^* H^p_{\rm Hdg}(Y),\qquad
     P_p=\{x\in D_p:i_*x\in A^{p+s}(Y)\}.
$$
由 V，$A^p(X)\subseteq P_p\subseteq D_p\subseteq H^p_{\rm Hdg}(X)$。写
$$
       \kappa_p=\dim(P_p/A^p(X)),\qquad
       \eta_p=\dim(D_p/P_p).
$$
这里 $D_p=H^p_{\rm Hdg}(X)\cap I^{2p}$。投影公式、V 的式 (2)–(3) 给
$$
 \begin{aligned}
     \eta_p&=\operatorname{rk}\left[h^s:
                \mathscr H^p(Y)\longrightarrow\mathscr H^{p+s}(Y)\right],\\

     \kappa_p&=\dim\frac{A^{p+s}(Y)\cap h^s H^p_{\rm Hdg}(Y)}{h^s A^p(Y)} .
 \end{aligned}                                                        \tag{1}
$$
故有
$$
       \boxed{\quad \dim\mathscr H^p(X)
          =\dim(H^p_{\rm Hdg}(X)/D_p)+\kappa_p+\eta_p .\quad}          \tag{2}
$$
这正是在 VI 式 (1) 中先作差分再取余核，与在 W1410 余核上作最长次差分之间，限制到有理霍奇系数的区别。这里比较先经有限截断扩系数到复数，再按 Tate 约定取有理霍奇方向，不假定一枚贝蒂有理向量本身在 $k$ 上有 de Rham 坐标。

在 $\bigoplus_j\mathscr H^j(Y)$ 上，$\eta_p$ 独立地贡献了 $\eta_p$ 条长度恰为 $s+1$ 的链。取 $\mathscr H^p(Y)$ 内代表 $z_a$，使各 $h^s z_a$ 独立，则所有
$$
                        h^j z_a,\qquad 0\le j\le s
$$
均非零并联合独立。可同时对所有 $p$ 这样取，所余末端因次数不同仍联合独立。若有关系，取最小的幂次 $j$，再乘 $h^{s-j}$ 得矛盾。故
$$
                   \sum_b\dim\mathscr H^b(Y)
                                \ \ge\ (s+1)\sum_p\eta_p.             \tag{3}
$$
同一批长度也是扭转差分 $N=\exp(h)-1$ 的最大可能长度，因 $N^s=h^s$ 且 $N^{s+1}=0$。

## 二　看不见的部分一定付出什么代价

有上界
$$
   \boxed{\quad
       \kappa_p\le
       \dim\big(R^{p+s}(Y)\cap i_*D_p\big)
                         -r_p(X)+r_{n-p}(X) .\quad}                  \tag{4}
$$
证明把 $P_p$ 与 $A^p(X)$ 同时送到 $A^{n-p}(X)^\vee$，用交配对。$P_p$ 的核经 $i_*$ 恰识别到 $R^{p+s}(Y)\cap i_*D_p$。确实，$i_*$ 在 $D_p$ 上为单射，由 V 式 (3)，并且
$$
                  \int_Y i_*x\,b=\int_X x\,i^*b ,
                \qquad i^*A^{n-p}(Y)=A^{n-p}(X).
$$
$A^p(X)$ 的核恰为 $R^p(X)$，其像的余维为 $r_{n-p}(X)$。于是两核的维数差加上两像的维数差，至多为 (4) 右边。还可将 $r_{n-p}(X)$ 替代为 $r_{m-p}(Y)$ 给较松的上界，因为 $i_*R^{n-p}(X)\subseteq R^{m-p}(Y)$ 且这里 $i_*$ 单射。该单射由 V 及 $A^{n-p}(X)\subset D_{n-p}$ 得到。

特别 $n=2p$ 时，两项相消，故
$$
                       \kappa_p\le r_{p+s}(Y).                       \tag{5}
$$
这时只要 $Y$ 的余维 $p+s$ 代数类在交数中没有非零核，在 $Y$ 的余核上取最长次差分就不会丢掉任何通过第一关的中次有理霍奇方向。

## 三　第一次失效时的两种几何后果

再假设 $n=2p$ 且 $\operatorname{Hdg}^{p-1}(X)=A^{p-1}(X)$。这适用于四维簇，亦适用于主册 W1128 所述最小维数的假想反例。由极化分解，$A^p(X)$ 包含全部非本原霍奇方向。中次本原霍奇方向上的交型定号，故 $R^p(X)=0$。此时 (4) 成为精确等式，给出同构
$$
             P_p/A^p(X)
                   \ \xrightarrow{\sim}\ R^{p+s}(Y)\cap i_* D_p .    \tag{6}
$$
具体先扣掉到 $A^p(X)$ 的交型正交投影，再施 $i_*$。因此若一枚非零
$$
           x\in D_p\cap A^p(X)^\perp
$$
存在，有以下二择。

* 若 $i_*x$ 代数，它就在 $Y$ 上给出一份**数值为零、上同调非零的实际有理代数循环类**。它还能用 $k$ 上的循环实现，理由见 II 的专门化。
* 若 $i_*x$ 非代数，则取任一有理霍奇延拓 $z$，$i^*z=x$。从 $z$ 到 $h^s z=e i_*x$ 在 $Y$ 上给出 $s+1$ 个不同余维的非代数有理霍奇类。在 W1410 的余核逐系数扩标量后，这是一条达到最大长度的真实链。

这里仅处理已在 $D_p$ 内的方向。若一枚有理霍奇类不在 $D_p$ 内，要先面对 (2) 的第一项，不能假定它有这样的 $z$。另外这两种后果本身都未被排除，所以上述公式不构成一般霍奇猜想的证明。
