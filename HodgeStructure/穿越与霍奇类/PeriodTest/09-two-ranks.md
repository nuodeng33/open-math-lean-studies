# 在一个点只量两阶秩，给出线性次数界

**依赖标记。** 下文用非约化完全交上从 $M(J^2)=0$ 得到基本流分解的手证。用到的精确输入在第 4 节写明。若该步通过审查，本页只需两个低阶的弱秩条件，完全不用真实轨迹光滑、秩可延续、无障碍到三阶或任何高阶。范围限定于普通射影空间的光滑超曲面。

## 1　两种二阶测量，任取其一

仍写 $m=n+1,\ n\ge2,\ S=\mathbb C[z_1,\ldots,z_{2m}],\ X=V(F)$ 光滑，$s=m(d-2),\ q=s-d$。令 $\lambda\ne0$ 为原始有理 $(n,n)$ 类，取原始周期 $L$、二阶泛函 $M$、$I=\operatorname{Ann}L$，记 $h_I(t)=\dim S_t/I_t$。定义
$$
 T=I_d,\qquad
 \Psi:\operatorname{Sym}^2 T\to I_q^\vee,\qquad
     \Psi(A,B)(R)=M(ABR).
$$
这是用一阶全消去的周期方程，在一阶切核上读取的二阶型，差固定非零因子。定义
$$
 c=h_I(d),\quad
 r_{\rm out}=\dim\operatorname{im}\Psi,\qquad
 r_{\rm in}=\operatorname{codim}_T\{A\in T:\Psi(A,T)=0\}.
$$

**候选结论。** 固定 $n$ 与 $\varepsilon>0$。存在常数 $C$，使得对所有正整数 $b$ 和 $d\ge Cb$，只要
$$
                    c\le b d^n/n!,\qquad
         \min(r_{\rm out},r_{\rm in})\le b d^n/n! ,                \tag{1}
$$
原类就是总次数不超过 $(1+\varepsilon)b$ 的若干互异不可约 $n$ 维子簇的本原类的有理线性组合。特别，实际分析的是二阶秩能否小到 $c_0 d^{n+1}$，不要求二阶型为零。若第一秩 $c$ 小而在这个程度上没有低次代数实现，则第二阶的输入和输出两种秩都必须升到至少常数乘 $d^{n+1}$，后一个说法精确采用 (1) 的逆否。

## 2　低次数上的公共零点

对任意齐次理想 $K\subset S$，有
$$
 \frac{h_K(v)}{\binom{v+2m-1}{2m-1}}\le
 \frac{h_K(u)}{\binom{u+2m-1}{2m-1}}\qquad (v\ge u).
                                                                    \tag{2}
$$
取初始单项式理想，不改变 Hilbert 函数。一个次数 $t+1$ 的标准单项式，把各个变量按其指数带权删一份，累计得到 $t+1$ 个次数 $t$ 的标准单项式。每个次数 $t$ 的标准单项式最多相应收到 $t+2m$ 份，故 $(t+1)h_K(t+1)\le(t+2m)h_K(t)$。迭代即得 (2)。

取 $\gamma=\lfloor\eta d\rfloor$，$\eta>0$ 仅依赖 $n,\varepsilon$，稍后取得足够小。$d$ 足够大时 $q\ge d$。Gorenstein 对偶和 (2) 给
$$
 h_I(\gamma)=h_I(s-\gamma)\le C_m h_I(d).
$$
由于 $d\ge C b$，放大 $C$ 可令 $h_I(\gamma)<\binom{\gamma+n+1}{n+1}$。故 $I_\gamma$ 的公共零点维数至多 $n$，否则在一个高维分量上存在 $n+2$ 份代数独立的一次式。一般选 $m$ 份 $Q_i\in I_\gamma$，可依次切割到余维 $m$，即取得正则列 $J=(Q_i)$。这里不假设 $J$ 约化。

## 3　小秩强迫低次平方的全部周期消失

任取 $Q,Q'\in I_\gamma$。若泛函
$$
                 \Phi(P)=M(QQ'P),\qquad P\in S_D,\quad D=s+d-2\gamma
$$
非零，令 $K=\operatorname{Ann}\Phi$。它是 Gorenstein 理想，socle 次数 $D$，且含整个梯度理想 $J_F$，因为 $M(F_i QQ'P)=L(\partial_i(QQ'P))=0$。

若 (1) 中小的是 $r_{\rm in}$，则
$$
                            h_K(d)\le c+r_{\rm in}.
$$
这是因为 $\Psi$ 的公共根基包含在 $K_d$。对 $A$ 属该根基，把 $QQ'P$ 拆为 $T$ 和 $I_q$ 的乘积之和，即可验证 $M(AQQ'P)=0$。

若小的是 $r_{\rm out}$，则
$$
                            h_K(q)\le c+r_{\rm out}.
$$
考察 $S_q\to S_{2d-2\gamma}^\vee,\ R\mapsto(P\mapsto M(QQ'R P))$。限制到 $I_q$ 后，转置像包含于 $\operatorname{im}\Psi$，因为每个 $P$ 可拆为两份 $d-\gamma$ 次式的乘积之和。其余方向的个数为 $h_I(q)=h_I(d)=c$。以上两种估计都使用同一份二阶数据，不预先以 $\lambda$ 的小秩推出 $M$ 本身小秩。

任一种情况下，对 $u=d$ 或 $q$ 用 (2)，有 $u\ge d,\ D-\gamma\ge u$，得
$$
            h_K(\gamma)=h_K(D-\gamma)\le 2 C'_m\,b d^n/n!.
$$
放大 $C$，同样迫使 $K_\gamma$ 的基点维数至多 $n$。取 $m$ 个 $\gamma$ 次式，再取 $m$ 份 $d-1$ 次梯度组合补成无射影公共零点的正则列，全部属于 $K$。该完全交商环的 socle 次数为 $m(\gamma-1)+m(d-2)=s+\delta$，其中 $\delta=m(\gamma-1)$。但
$$
 D=s+d-2\gamma>s+\delta
$$
由 $(m+2)\eta<1$ 成立。完全交商环不可能满射到次数 $D$ 仍非零的商环。矛盾。因此 $\Phi=0$ 对所有 $Q,Q'$ 成立，特别
$$
                              M(J^2)=0 .                            \tag{3}
$$

## 4　实际支撑和精确次数

这里使用非约化基本流重构的下列输入。设 $J$ 如上，$d>\delta+\gamma$ 且 (3) 成立。选 $m$ 份一般方向梯度 $g$ 补齐 $J$ 为 Artin 完全交，记其迹为 $\tau$。$L(P)=\tau(\ell P)$，$\deg\ell=\delta$，$I=(J,g):\ell$。原类落在 $X$ 所含的 $V(J)$ 的若干约化分量的本原类张成中。$\ell$ 在 $S/J$ 中为这些分量基本流在所选方向的系数之和，每项带一份非零常数。把这些有效分量的约化并记为 $W$。在每个有效分量通点，$\ell$ 是非零 socle 元。确实，[非约化分量的对偶迹](./08-nonreduced-trace.md)给出 $(\det A)\det(\partial_x u)$，其中 $u$ 是切出约化光滑通点的局部参数，$Q=A u$。一般方向使第二因子为单位。第一因子按 Koszul 顶外幂是约化点剩余域到局部 Gorenstein 商环的单射像。

因此对 $t<d-1-\delta$，$P\in I_t$ 给 $\ell P\in J$，迫使 $P$ 在所有有效分量上消失。若记 $h_W$ 为约化齐次坐标环的 Hilbert 函数，则
$$
           h_W(t)\le h_I(t)\quad(0\le t\le t_0=d-2-\delta).
$$
在 $t=t_0$ 上用一次靠近 $q$ 的反向对偶，避免把前面的大常数带进最终次数
$$
 h_W(t_0)\le h_I(q+\delta+2)
       \le\left(1+\frac{\delta+2}{q+1}\right)^{2m-1} c .             \tag{4}
$$
第二步由 (2) 逐项比值。设 $k=\deg W$，一般投影到 $\mathbb P^{n+1}$ 为次数 $k$ 的约化超曲面，故
$$
              h_W(t_0)\ge
        \sum_{j=0}^{\min(k,t_0+1)-1}\binom{t_0-j+n}{n}.             \tag{5}
$$
投影的一般一一性与式子的证明见低次数独立复证第 2 节。

若 $k>(1+\varepsilon)b$，保留 (5) 中前 $p=\lfloor(1+\varepsilon)b\rfloor+1$ 项。取 $\eta$ 足够小再取 $C$ 足够大，使 $p\le t_0$ 且
$$
     (1+\varepsilon)(1-m\eta-(3+\varepsilon)/C)^n
                    >(1+m\eta+2/C)^{2m-1}.
$$
这是可行的，因为两侧在 $\eta,1/C\to0$ 时分别趋向 $1+\varepsilon$ 与 $1$。用 $q\ge d$、$\delta\le m\eta d$ 和 $d\ge C b$，式 (5) 下界 $p(t_0-p+1)^n/n!$ 严格超过 (4)，矛盾。所以 $k\le(1+\varepsilon)b$。由原类有理，复张成可改为有理张成，证毕。

本页的两阶秩论证与仿射族论证可彼此独立查验。前者适用于射影空间环境中某一个点，依赖非约化基本流的手证。后者适用于一般固定光滑环境的高次截面，使用真实分支余维和单值，避免非约化基本流重构。二者都没有给出任意原类的秩上界。
