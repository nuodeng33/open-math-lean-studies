# 尖点双核在任意光滑仿射曲线上的整公式

接主册 1398。取 $k=\overline{\mathbb Q}$，$X$ 为任意光滑复射影簇。令 $U=\operatorname{Spec}B$ 为光滑仿射复曲线，$P_i$ 为有限多个互异点，在每个点选局部参数 $t_i$。给每点一份含零、余集有限的加法子半群 $S_i\subset\mathbb N$，记其正整数缺口集 $G_i=\mathbb N\setminus S_i$。令
$$
 A=\{b\in B:[t_i^j]b=0\ \text{对每个 }i,\ j\in G_i\},\qquad
                T=\operatorname{Spec} A .
$$
加法封闭性保证 $A$ 为环。$U$、参数、点都无需在代数数域上定义。下文的 $XU,XT$ 表示在 $\mathbb C$ 上取积，但 Hochschild 及负循环群均在 $k$ 上取。写
$$
       V=HH_0(X/k)=\bigoplus_q H^q(X,\Omega^q_{X/k}),\qquad
                         W=\bigoplus_i V^{G_i}.
$$
对 $\eta\in HN_1(XU/k)$ 先取 Hochschild 边缘，再按普通 HKR 在 $P_i$ 的形式盘展开。规定 $dt_i$ 在最前时取正，定义
$$
       J_{ij}(\eta)=
       \frac1j[t_i^{j-1}]\,\iota_{\partial_{t_i}}\bar\eta,\qquad j\in G_i.   \tag{1}
$$
逐项定义可直接在有限仿射覆盖的 Čech 复形上完成，按张量总次数调整符号。所有 $X/k$ 的底域微分都保留。展开的精确含义是在各阶 $\mathbb C[t_i]/t_i^N$ 中取绝对微分，再取相容的有限系数，不假定不连续的形式幂级数微分只有一个基向量。

**公式。** 对上述任意资料，有加法群同构
$$
\begin{aligned}
 \operatorname{coker}\big(HN_1(XT/k)\to HN_1(XU/k)\big)
              &\xrightarrow[\sim]{\,J\,} W ,\\
 \ker\big(K_0(XT)\to K_0(XU)\oplus HN_0(XT/k)\big)
              &\simeq W/J\operatorname{ch}^{-}K_1(XU).                  \tag{2}
\end{aligned}
$$
右端下式仅扣整像。更换参数若改变指定的半群环，左侧的 $T$ 也随之改变。普通尖点 $S_i=\{0\}\cup\{e_i,e_i+1,\ldots\}$ 的环则与参数无关。以下先证明两式之间的过渡及显式读数的必要性、满性，[246](./246-cusp-local.zh.md) 给核的证明。

## 1. 整类与相对负循环

取整数 $e_i\ge2$ 大于 $G_i$ 的所有元素，令 $I=\prod_i\mathfrak m_i^{e_i}$，则 $I\subset A$ 是与 $B$ 共用的理想，各幂也相同。$B$ 在 $A$ 上有限，因为 $B/A$ 有限维，故 $A$ 由 Artin–Tate 引理为有限型复代数。按中国剩余，$A/I$ 是各点保留幂次 $j\in S_i,\ 0\le j<e_i$ 的截断子环的积，特别约化与 $B/I$ 的约化相同。$U\to T$ 有限，离开该处为同构，在这些点一对一且剩余域同构。

用 [CHSW 关于无穷小 $K$ 理论的切除、下降及幂零不变性](https://arxiv.org/pdf/math/0502255#page=14)，在 $X$ 的各仿射交集上先沿共用理想切除，再在两个有限截断上约化，得
$$
             K(XT,XU)\simeq HN(XT,XU/k).
$$
两端均表示归一化拉回的同伦纤维。取 $R=\pi_0HN(XT,XU/k)$。比较两行长正合列，整正规化限制核为
$$
                   R\big/\partial\operatorname{ch}^{-}K_1(XU).
$$
再要求负循环像也零，即把分子换成 $\partial HN_1(XU/k)$。这正是 (2) 第一式的余核，故得第二式。同时 $R$ 与 $\partial HN_1(XU/k)$ 都是有理向量空间，任取一份补空间可把正规化限制核分成第二行加一份有理向量空间。这里不要求劈裂规范。

## 2. 缺口方向与绝对微分

在局部参数的 $N$ 阶截断上，每个 $X$ 仿射图的环 $D$ 给出绝对形式分解
$$
 \Omega^q_{D[t]/(t^N)/k}
 \simeq \Omega^q_{D/k}[t]/(t^N)
        \oplus dt\wedge\Omega^{q-1}_{D/k}[t]/(t^{N-1}).
$$
这里利用特征零。$D$ 包含全部复系数，未把它们在 $k$ 上的导数设零。若函数为 $h t^s$，则
$$
                   d(h t^s)=t^s d_{D/k}h+s h t^{s-1}dt .            \tag{3}
$$
对来自 $XT$ 的各式只会出现 $s\in S_i$。任意普通形式在 $dt$ 方向产生幂次 $j-1$，其 $j$ 都是各个这样的 $s$ 之和，且至少一次取了正次数，故 $j\in S_i$。从 Hochschild 到普通分次形式的归一 HKR 映射对奇异源照样自然，因而 (1) 在来自 $XT$ 的所有类上为零。此处只用了投影到普通形式，没有把奇异环上的 HKR 当成同构。

反过来，按中国剩余取 $f\in B$，其在所选点模 $t_i^{e_i}$ 等于一枚 $t_i^j$，在其它点的所需截断全为零。给 $v\in V$，取
$$
                 \mathcal B(fv),\qquad
                 \mathcal B:HH_0\longrightarrow HC_0\longrightarrow HN_1 .
$$
忘到 Hochschild 后是外微分。(3) 中只有第二项进入 (1)，而 $f\,dv$ 也没有 $dt_i$。故恰得到这一个缺口上的 $v$。这证明 $J$ 满。
