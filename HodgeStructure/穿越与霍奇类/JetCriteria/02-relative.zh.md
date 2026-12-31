# 相对提升的精确算术判据测量紧支撑提升

沿用[第 1 份](./01-finite.zh.md)。记
$$
 H=H^nD_\mathbb C(X,B),\qquad
 P=\ker[H^n_{\mathrm{dR}}(X)\to H^n_{\mathrm{dR}}(B)].
$$
$H$ 即 $X\setminus B$ 的紧支撑上同调。$P$ 是本原部分。确实 Gysin 复合为杯乘 $[B]$，且 $H^n(B)\to H^{n+2}(X)$ 由弱 Lefschetz 和对偶单射。以下只需 $P$ 的核定义。

## 1　读数的核

定义 $F^aH$ 为 $H^n(F^aD_\mathbb C(X,B))$ 的像。由
$$
 F^aD_\mathbb C(X,B)\longrightarrow D_\mathbb C(X,B)
 \longrightarrow R\Gamma(G_{a,1,\mathbb C})
 \tag{1}
$$
及 $H^{n-1}(G_{a,1,\mathbb C})=0$，这里是单射。$F^aH\to F^aP$ 满射，直接用 $X,B$ 光滑射影时滤过复形上同调分别单射到总上同调，再取对的长正合列。

写 $\rho_a:F^aH\to H^n(F^aD_\mathbb C(T,B))$ 为限制，则
$$
 \boxed{\ker\rho_a=F^{ma}H.} \tag{2}
$$
证明如下。$H^{n-1}(C_{a,m,\mathbb C})$ 通过连接单射到 $H^n(G_{a,m,\mathbb C})$。其与 $\rho_a$ 的复合等于
$$
 F^aH\subset H\to H^n(G_{a,m,\mathbb C})
$$
至多差一个全局符号。这来自取限制 $X\to T\to B$ 的复形纤维图，也可由 (1) 的零同伦在模 $G_{a,m,\mathbb C}$ 下直接读取。这里把 $D_\mathbb C(X,T)$ 与 $D_\mathbb C(X,B)$ 作了自然识别。

$H^n(G_{a,m,\mathbb C})$ 和 $H^n(G_{ma,1,\mathbb C})$ 均通过零次投影单射到 $H^n(X,I^{ma})$，因其各项只有第 $n$ 次上同调能非零。按次数截短并包含幂次给比较 $G_{ma,1,\mathbb C}\to G_{a,m,\mathbb C}$，它与 $D_\mathbb C(X,B)$ 上的映射相容，零次为恒等。因而 $H$ 映到两者的核相同，后者的核由 (1) 恰为 $F^{ma}H$。这证明 (2)。

对任意 $u\in H^n(F^aD_\mathbb C(X))$ 和 $v\in H^n(F^aD_\mathbb C(T,B))$，它们在 $H^n(F^aD_\mathbb C(T))$ 的像相等，当且仅当存在 $\gamma\in F^aH$ 同时送到 $u$ 与 $v$。事实上
$$
 F^aD_\mathbb C(X,B)\to
 F^aD_\mathbb C(X)\oplus F^aD_\mathbb C(T,B)
 \xrightarrow{\mathrm{res}-\mathrm{forget}}F^aD_\mathbb C(T)
$$
是正合三角。取 $v=0$ 得
$$
 \ker\!\left(F^aH^n_{\mathrm{dR}}(X)
      \to H^n(F^aD_\mathbb C(T))\right)=F^{ma}P.
 \tag{3}
$$
这里没有假设 $H^n(F^aD_\mathbb C(T,B))\to H^n(F^aD_\mathbb C(T))$ 为单射。其核可以有来自 $B$ 上一次数的项。

## 2　算术微分落在哪个群上

在光滑对 $(X,B)$ 的绝对 de Rham 复形中用底形式数过滤。模去至少两份底形式后得到短正合列，外项为
$$
 \Omega^1_{\mathbb C/\mathbb Q}\otimes F^{a-1}D_\mathbb C(X,B)[-1]
 \quad\text{和}\quad F^aD_\mathbb C(X,B).
$$
这里及下文的短正合列取复形代表，取导出全局截面后用正合三角。连接给算术 Gauss–Manin 联络
$\nabla_H:F^aH\to\Omega^1_{\mathbb C/\mathbb Q}\otimes F^{a-1}H$。
与忘记 $B$ 后的 $\nabla_X$ 相容。此构造也可对照 [Katz–Oda 的原始联络构造](https://doi.org/10.1215/kjm/1250524135)，这里直接按连接定义。

相同的过滤可施于 $G_{a,1,\mathbb Q}$、$G_{a,m,\mathbb Q}$、$C_{a,m,\mathbb Q}$。例如 $G_{a,m,\mathbb Q}$ 的一份底形式片在次数 $i$ 中的幂为 $m(a-i)=m((a-1)-(i-1))$，恰给同一规则。相容性可以直接沿着
$$
 F^aD_\mathbb Q(X,B)\longrightarrow
 R\Gamma(C_{a,m,\mathbb Q})[-1]
$$
读取，此箭头由 (1) 中的零同伦和 $D_\mathbb Q(X,B)\to R\Gamma(G_{a,m,\mathbb Q})$ 构造。为避免把同伦选择当成附加数据，可用 $X$ 的形式复形到三套有限商取映射锥，箭头就是限制及商映射。绝对复形在模去至少两份底形式后，$D_\mathbb Q(T)\to D_\mathbb Q(B)$ 仍是等价，因为两套理想幂仍然余终。于是连接的自然性给出
$$
 d_{\mathbb Q}(\rho_a\gamma)=
 \pm(1\otimes\rho_{a-1})(\nabla_H\gamma)
 \tag{4}
$$
左边用第 1 份式 (4) 作零次读数。符号不影响消失。

## 3　必要且充分

取 $a=p$，令 $\alpha\in F^p H^n_{\mathrm{dR}}(X)$。以下等价。

1. 有 $z\in K_0(T)_\mathbb Q$，满足 $z|_B=0$ 于 $K_0(B)_\mathbb Q$ 且 $\operatorname{ch}^-_{p,\mathbb C}(z)=\alpha|_T$。
2. 存在 $\gamma\in F^pH$ 映到 $\alpha$，并且
$$
 \boxed{\nabla_H\gamma\in\Omega^1_{\mathbb C/\mathbb Q}
       \otimes F^{m(p-1)}H.} \tag{5}
$$

第一条中 $z$ 来自 $K_0(T,B)_\mathbb Q$。其绝对负循环第 $p$ 片在复数底的像为某个 $v$，由第 1 节取 $\gamma$，再用 (4)、(2) 得到 (5)。反过来给定这样的 $\gamma$，由 (4)、(2) 知 $\rho_p\gamma$ 的绝对微分为零。第 1 份式 (4) 直接给绝对提升，再用负循环分解和 Goodwillie 比较即可取 $z$。这一步不需要在 $X$ 上选绝对滤过提升。

对于没有 $z|_B=0$ 限制的 $z$，总有较弱必要条件
$$
 \nabla_X\alpha\in\Omega^1_{\mathbb C/\mathbb Q}\otimes F^{m(p-1)}P .
 \tag{6}
$$
实际的 $\operatorname{ch}^-_{p,\mathbb Q}(z)$ 给绝对提升，所以 $\alpha|_T$ 的第一次连接为零。将 (3) 用于 $a=p-1$ 即得。不能把 (6) 当作 (5)，也不能只验证 $\nabla_X\alpha=0$ 就推出相对结论。

## 4　一个正例与量词

若 $X,B$ 及 $F^pP$ 中的 $\alpha$ 都在 $\overline{\mathbb Q}$ 上有 de Rham 定义，则 $F^pH\to F^pP$ 也在该域上满，故可取代数数域上的 $\gamma$，有 $\nabla_H\gamma=0$。于是对每个 $m$ 有实际的相对 $K_0$ 原像，可选择相容的相对虚类。确实每一层在第 1 份式 (4) 的绝对相对原像唯一，其他负循环片一律取零，再用自然比较。这一结论不要求 $\alpha$ 是 Betti 有理类。它本身不提供 $X$ 上的代数循环，亦没有把不同阶数的代表代数化。

若要求 (6) 在所有 $m$ 成立，则必有 $\nabla_X\alpha=0$。对只用 $m=2$ 的全称命题也可检出完整算术联络。取 $(\mathbb P^1)^6$ 上三对点类之差的乘积 $\tau$，它是非零水平本原 $(3,3)$ 类。以 $\alpha\boxtimes\tau$ 和 $p+3$ 使用 (6)。$\nabla_X\alpha$ 的第一 Hodge 指数至多 $2p$，外乘后至多 $2p+3$，而界为 $2p+4$，故 $\nabla_X\alpha=0$。此为全称必要条件，不是给定单个截面上的充分性。
