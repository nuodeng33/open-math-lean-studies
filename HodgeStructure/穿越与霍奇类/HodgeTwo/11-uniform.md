# 11　平方十极化的一列特殊族同时达到全部周期

沿用 [07](./07-pencils.md) 的双平面曲面。改取
$$
 h=e_1+f_1,\qquad w=e_2+5f_2,\qquad z=e_3+f_3,\qquad
 X_d=M(w,d).
$$
$d$ 为大于五的正整数，满足
$$
 d\text{ 为奇数},\quad v_5(d)=1,\quad
 \text{每个素数 }p\ne5,\ p\mid d\text{ 时， }-5\text{ 是模 }p\text{ 的平方}.
\tag{1}
$$
例如 $d=5\cdot3^a7^j$，$a,j$ 均为正整数。令 $b$ 为 $(0,z,0)$ 的 Mukai 像，允许总符号。则同一个 $X_d$ 上有
$$
 \boxed{\quad i_{\rm alg}(X_d,[b/m])=i_H(X_d,[b/m])
                           =m^2\gcd(m,10)\quad(m\ge1).\quad}
\tag{2}
$$
且每个右端秩都能由全局扭曲向量丛达到。下一份将把这些族同时放到主卷第 857 份的固定标记里，并证明其并在复解析拓扑下稠密。

## 1　极化与下界

在 $v^\perp$ 内用 $e_0=(0,0,-1),\,f_0=(1,0,0)$ 作双曲基。按 07 的记号处理 $B$ 场的符号，必要时把 $w$ 整体换号。可在格中写
$$
 v^\perp= U_0\perp U_2\perp U_3\perp E_8(-1)^{\oplus2}
                   \perp\mathbb Z\delta,\quad \delta=e_1-f_1,\quad
 N=\langle x=e_0,\ y=d f_0+w\rangle .
$$
方向 $x,y$ 可同时反号，以便 $x$ 对应实际的支撑超平面类。下面计算对同时反号不变。此时
$$
 x^2=0,\quad (x,y)=d,\quad y^2=10,\quad
 (\delta,x)=(\delta,y)=(\delta,b)=0 .
$$
$y$ 本原且可除度一，因 $(y,f_2)=1$，这里允许基向量同步改号。它在含丰沛类的正锥分支，因 $x$ 非零半丰沛且 $(x,y)>0$。$Q(Ax+By)=dAB+5B^2$ 总被五整除，故无平方负二。又 $N$ 模二非退化，故不含可除度二的本原向量。由 [Debarre 综述定理 3.16](https://perso.imj-prg.fr/wp-content/uploads/debarre-pub/HKsurvey.pdf#page=24) 的四维丰沛锥刻画，$y$ 丰沛。

$b$ 与 $T$ 内的 $f_3$ 配对为一或负一。故精确周期为 $m$ 且完全可见。$Q(b)=1$，$(b,N)=0$，$N$ 模五全迷向。由 [05](./05-unified.md) 得到 (2) 的霍奇指数。

## 2　实际代数上界的三种构造

先处置一次素数幂周期。若 $m=5^a$，$a\ge1$，由 [10 式 (5)](./10-any-class.md) 直接得到代数上界 $5m^2$，因为 $d$ 中只含一份五。

其余素数幂用 [06 第一节](./06-rank-eight.md) 的 Markman 构造的一般秩版本。具体所需的格条件是
$$
 \Delta^2=-2,\ \operatorname{div}(\Delta)=2,\quad
 H\in \Delta^\perp\text{ 本原},\quad Q(H)=rs,\quad
 r\ge2,\ s>0,\ \gcd(r,s)=1 .
$$
这些条件给出 $[\Delta/2-H/r]$ 扭曲的秩 $2r^2$ 代数向量丛。确实 $\Delta^\perp$ 为 K3 格，由可除度二及平方负二，$L=\Delta^\perp\perp\mathbb Z\Delta$。取 K3 周期使 $H$ 为唯一的本原丰沛方向，必要时调极化符号和取向。单值群等于 $O^+(L)$，故可实现指定平行移动。用 [Markman 第八节](https://arxiv.org/pdf/2204.00516#page=34) 的向量 $(r,H,s)$ 代替 $(2,H,1)$，[式 (7.11)](https://arxiv.org/pdf/2204.00516#page=33) 给出的第二侧正规化一陈正是 $H/r-\Delta/2$。不借目标周期与 $N$ 的判别式互素。

**二幂。** 令 $r=m=2^a,\ a\ge1$。取
$$
 \Delta=\delta+r x,\qquad
 H=-b+\frac{rd}{2}\delta+A x+y.
$$
有 $\Delta^2=-2$，所有配对偶，故可除度二。又 $(H,\Delta)=0$，$(H,f_3)=\pm1$，且
$$
 Q(H)=6-r^2d^2/4+dA,\qquad
 \Delta/2-H/r-b/r=(1-d)\delta/2+(r^2/2-A)x/r-y/r.
$$
右式属于 $L+N_\mathbb Q$。因 $d$ 奇，可选 $A$ 使 $Q(H)\equiv r\bmod 2r$ 且正。故 $s$ 奇，取得秩 $2m^2$。

**奇素数 $p\ne5$。** 设 $m=p^a$，取 $r=2m$，$B$ 为奇整数，并置
$$
 \Delta=\delta+2m x,\qquad
 H=-2b+mdB\,\delta+A x+B y .
$$
仍有 $\Delta^2=-2$、可除度二及 $(H,\Delta)=0$。$H$ 在 $f_2,f_3$ 处的读数为 $\pm B,\pm2$，所以本原。又
$$
 \Delta/2-H/r-b/r=(1-dB)\delta/2+m x-(A x+B y)/(2m)
          \in L+N_\mathbb Q ,
$$
$$
 Q(H)=4+(5-m^2d^2)B^2+dAB.
$$

* $p\nmid d$ 时取 $B=1$。因 $d$ 与 $4mp$ 互素，可取 $A$ 使 $Q(H)>0$ 且 $Q(H)\equiv 2m\bmod4mp$。
* $p\mid d$ 时，由 (1)，$4+5B^2$ 模 $p$ 有非零简单根。令 $F(B)=4+(5-m^2d^2)B^2$。逐次提升使 $F(B)\equiv0\bmod p^a$，并在最后一步选非根的下一位，使 $v_p(F(B))=a$。这是因为 $F'(B)$ 在该根处为单位。再加 $p^{a+1}$ 的倍数可令 $B$ 为正奇数。取 $A\equiv0\bmod p^{a+1}$ 且 $A\equiv2\bmod4$，并令 $A$ 足够大。此时 $F(B)\equiv0\bmod4$，故 $Q(H)$ 在二处恰有一份二，在 $p$ 处恰有 $a$ 份 $p$。

两种情形均有 $Q(H)=rs$ 且 $\gcd(r,s)=1$，取得秩 $8m^2$ 的实际扭曲丛。由于本处周期只有奇素数 $p$，指数整除 $m^2$。

## 3　合并而不改变标记向量

给定 $m=\prod_i m_i$ 为各素数幂分解，取整数 $c_i$ 使 $1/m\equiv\sum_i c_i/m_i\bmod\mathbb Z$。每个 $c_i$ 与 $m_i$ 互素，故 $[c_i b/m_i]$ 与 $[b/m_i]$ 在所有域扩张上同时劈开，指数相同。由 [09 第二节](./09-attainment.md) 的整秩实现，可给每一分量取准确最小秩的全局扭曲丛，它们的张量积即具 (2) 的目标秩。这里处理的是所有 $m$ 的同一枚 $b$，无需改变 $X_d$。
