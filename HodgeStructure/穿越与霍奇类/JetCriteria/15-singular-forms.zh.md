# 在允许奇异的参数族上控制由环境生成的留数

**手证，待独立复核。** 固定光滑射影 $X$，$\dim X=2p$，$p\ge2$，$L$ 很丰沛，$0<\varepsilon<1$。给 $f\in H^0(X,L^d)$ 非零，$B=(f=0)$。另给有限维参数空间 $V$ 和一阶变动 $u:V\to H^0(X,L^d)$。允许 $B$ 奇异，甚至允许总关联在这一条纤维上奇异。记
$$
 E=\Omega^1_X\oplus(V^\vee\otimes\mathcal O_X),
 \quad b=\operatorname{rank} E,\quad
 W=\langle f,u(V)\rangle,\quad
 \tau=(d_Xf,u)|_B\in E(B)|_B .
$$
这里 $d_X f$ 在 $B$ 上内禀有定义。定义普通相干层
$$
 M_r=\Lambda^{b-r}E+
       \frac{\tau}{f}\wedge\Lambda^{b-r-1}E
 \ \subseteq\ \Lambda^{b-r}E(B).
 \tag{1}
$$
即在限制到 $B$ 后取 $\tau\wedge$ 之像的逆像。局部提升 $\tau$ 或换方程不影响 (1)。外幂负次或超过秩时取零。我们只用环境生成的留数，不假定所有奇异对数形式都由这条公式给出。

**命题。** 对任意固定的 $r\ge0$，当 $d$ 充分大且
$$
 \operatorname{codim} W\le (1-\varepsilon)\frac{d^p}{p!},
 \tag{2}
$$
有 $H^p(X,M_r)=0$。将用于 $r=p-1$。

## 1　光滑情形的准确外引

以下在维数 $a$ 的光滑超平面切片 $X'$ 上也用同一记号。若 $\tau$ 在 $B$ 上无零点，线性族 $f+u(v)$ 的总关联在中心纤维附近光滑。此时 (1) 是
$$
 \left(\Omega^r_{X'\times V,\mathcal B}|_{X'\times\{0\}}\right)^\vee
       \otimes K_{X'}\otimes\det V^\vee .
$$
在局部以 $\tau$ 为标架首向量，限制核是
$f\Lambda^r E+\tau\wedge\Lambda^{r-1}E$，楔积对偶给上式。限制核和中心纤维的基变换正合，因为总关联是对参数平坦的 Cartier 族且此时光滑。可将底缩小到零附近。

据 [Otwinowska 命题 1.2，特别是第 1.3.5 节的带扭转版本](https://arxiv.org/pdf/math/0403150#page=8)，在 $a\ge2$、$r$ 固定、$\tau$ 无零点且 $\operatorname{codim}W\le(1-\delta)d$ 时，
$$
 H^1(X',M_r(l))=0\qquad(l\ge0)
 \tag{3}
$$
对一切充分大 $d$ 成立。确实取该文 $N=a-1,q=a-2$ 和其形式阶数 $r$，在对偶前是 $H^{a-1}$，该文的扭转参数上界取零。实际的仿射微分像 $u(V)$ 相比 $W$ 余维至多再加一，可把 $\delta$ 减半。这里 $M_r(l)$ 表示张量 $L^l$。

## 2　一般超平面切片

取一般 $H\in|L|$，在 $H$ 上以 $f|_H,u|_H$ 定义 $E_H,\tau_H,M_{r,H}$。一般性保证 $f|_H\ne0$，并保证 (1) 所定义的子层限制后仍嵌入所示环境丛，只须避开相干商层的有限多个关联点。余法丛正合列为
$$
 0\to L^{-1}|_H\to E|_H\to E_H\to0.
$$
按 (1) 的生成定义，投影给满射
$$
 M_r|_H\twoheadrightarrow M_{r-1,H}.
$$
记核为 $D$。沿第一条线楔乘给单射
$$
 0\longrightarrow M_{r,H}(-1)\longrightarrow D\longrightarrow R\longrightarrow0,
 \qquad \operatorname{Supp}R\subseteq Z(\tau_H)\subset B\cap H .
 \tag{4}
$$
确实，切片下的普通生成元和留数生成元都可局部提升。与余法丛楔乘消去提升的歧义，且在环境丛中可见单射。若 $\tau_H$ 不为零，局部选分裂并以 $\tau$ 为补空间的首个向量，直接检查核恰为上述像。离开除子时则是普通外幂序列。**这里只要求差出现在核的商上**。若直接取解消上所有形式的推前，右边的满射未必成立。

记 $c=\operatorname{codim}W$。由 Green 超平面限制定理，切片上的余维至多是 Macaulay 下移 $c_{\langle d\rangle}$。用的是 [Otwinowska 引理 1.3.1、1.3.2 及其证明](https://arxiv.org/pdf/math/0403150#page=9) 中关于线性空间的部分，和总关联是否光滑无关。过渡到齐次多项式空间时，用 Serre 消失保证所有固定光滑切片在充分大次数的限制满射。于是若
$c\le(1-\delta)d^i/i!$ 且 $i\ge2$，切后
$$
 \operatorname{codim} W_H\le (1-\delta')d^{i-1}/(i-1)!
$$
其中 $\delta'>0$ 与 $d$ 无关。若 $i=1$ 则切后余维为零。

在 $i\ge2$ 时，$Z(\tau_H)$ 的支集维数至多 $i-2$。否则 $W_H$ 在某个维数至少 $i-1$ 的簇上全为零。由该簇上 $i$ 个独立线性坐标的 Noether 归一化，次数 $d$ 的截面限制秩至少 $\binom{d+i-1}{i-1}$，与上界矛盾。类似地在 $i=1$ 切片前 $Z(\tau)$ 最多为有限集，切片后为空。

## 3　控制一次上同调的终点

设环境维数为 $a=p+1$，余维 $c\le(1-\delta)d$。先证
$$
 H^2(X',M_{r+1}(l))=0\qquad(l\ge0).
$$
一般超平面上余维为零，$\tau_H$ 无零点。由 (4) 和 (3)，对所有 $l\ge0$ 有
$H^1(H,M_{r+1}|_H(l+1))=0$。用
$$
 0\to M_{r+1}(l)\to M_{r+1}(l+1)\to M_{r+1}|_H(l+1)\to0
$$
从 Serre 大正扭消失往下归纳即可。

现在取 $g\in H^0(X',L^d)$ 在有限集 $Z(\tau)$ 上处处不消失，用参数 $V^+=V\oplus\mathbb C$ 和 $u^+=(u,g)$。于是 $\tau^+$ 处处非零。沿新增常线作同一外幂计算，给出
$$
 M^+_{r+1}\twoheadrightarrow M_r,\qquad
 0\to M_{r+1}\to\ker(M^+_{r+1}\to M_r)\to R'\to0,
 \quad \dim\operatorname{Supp}R'\le0 .
$$
由 (3) 第一项 $M^+_{r+1}(l)$ 的一次上同调消失，核的二次上同调由上一段和有限支撑消失。故即使原来的 $\tau$ 有零点，仍得 $H^1(X',M_r(l))=0$，一切 $l\ge0$。

## 4　从终点升回

在维数 $a=p+i$ 的切片上证明 $H^i(M_r(l))=0$，$1\le i\le p$，$l\ge0$，要求余维上界为 $(1-\delta)d^i/i!$。上节处理了 $i=1$。若 $i\ge2$，一般超平面上的归纳假设给出
$$
 H^{i-1}(M_{r,H}(l))=H^{i-1}(M_{r-1,H}(l+1))=0.
$$
$r=0$ 时第二项按零处理。由 (4)，$R(l+1)$ 支撑维数至多 $i-2$，故 $H^{i-1}(M_r|_H(l+1))=0$。再由大正扭起往下归纳。令 $i=p,l=0$ 即得命题。

这里可严格统一所取的一串一般切片与 $d$ 下界。若命题失败，取趋于无穷的可数个反例次数及其相应数据。在复数上逐次选择一条共同的光滑超平面旗，满足这些可数多个反例所需的所有一般性条件。每个光滑切片此时都固定了，所用 (3) 及各个 Serre 限制的下界也就固定了。舍去有限个小次数后即可对全部余下反例实施上述有限归纳，矛盾。
