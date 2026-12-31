# 少量参数下同时保留全部中次绝对滤过及任意自乘的读回（一）

以下为几何手证。参考第 1249、1250 份及 JetCriteria/05–08。第 05 份对特定标量乘法用了更少的参数。本页的目的在于**同一份线性系**控制保留参数微分后的限制核，下一页把它用到任意自乘。结论不构造未知霍奇类的代数代表。

固定光滑连通复射影 $X$，$\dim X=2p=n\ge4$，$L$ 很丰沛。对每个充分大的整数 $d$，给出维数只依赖 $p$ 的无基点子空间
$$
                 W\subset H^0(X,L^d)
$$
使任意包含它的子空间 $V$，对 $B\in\mathbb P(V)$ 的很一般光滑成员，至少有
$$
 \mathbb H^{2a}(X,\Omega_{X/\mathbb Q}^{\ge a})
       \xrightarrow{\sim}\mathbb H^{2a}(B,\Omega_{B/\mathbb Q}^{\ge a}),
                  \qquad 0\le a\le p.                                    \tag{1}
$$
同一 $B$ 可同时处理下一页的全部幂。允许扩大 $V$ 以经过预先给定的任意成员，结论仍只在很一般光滑成员上成立。

## 一　稀疏单项式

固定 $N=2p+1$ 个无公共零点的 $L$ 截面 $x_1,\dots,x_N$。它们定义有限满射 $X\to\mathbb P^{N-1}$。取 $R=\mathbb C[x_1,\ldots,x_N]$。把这 $N$ 个坐标分为 $b$ 个非空块，选整数 $h\ge2$ 使
$$
            (p-1)h\ge N+1+(b-1)(h-1).                                \tag{2}
$$
以下为可用选择。
$$
(h,b)=
\begin{cases}
(6,1)&p=2,\\
(4,1)&p=3,4,\\
(3,\lfloor(p-3)/2\rfloor)&p\ge5.
\end{cases}
$$
按 $d=hq+e$, $0\le e<h$，对每个只在一块上非零、$|\beta|=h$ 的向量取
$$
                w_\beta=x^{q\beta}x_{\min\operatorname{supp}\beta}^{e}.
$$
它们张成 $W$。特别有全部 $x_i^d$ 和每块内任两不同坐标的一份混合单项式。若各块大小 $N_j$ 尽量相等，则对充分大的 $d$
$$
         \dim W=\sum_j\binom{N_j+h-1}{h}.
$$
因 $q>e$，单项式互异。此数为 $10p+O(1)$，具体 $p=21$ 时可取七个五元块和两个四元块，维数 $245+40=285$。

## 二　两个线性结论

写 $F_t=H^0(X,F\otimes L^t)$。对固定有限多组向量丛 $F$、$d$ 足够大，$V\supset W$，同时有
$$
\begin{aligned}
    V F_{(k-1)d}&=F_{kd}                     &&(k\ge p),\\
 \wedge^2 V\otimes F_{(k-2)d}\longrightarrow
        V\otimes F_{(k-1)d}&\longrightarrow F_{kd}\longrightarrow0
                    \quad\text{中间及右端正合} &&(k\ge p+1).                \tag{3}
\end{aligned}
$$

先在任一固定移位 $R(-c)$ 和 $W$ 上证。取总次数 $kd-c$ 的单项式 $x^\gamma$，令 $u=q+e$、$m_i=\lfloor\gamma_i/u\rfloor$。当 $k=p$ 或 $p+1$ 且 $d$ 足够大时，
$$
        |m|>(kd-c)/u-N,\qquad |m|\ge kh-N.
$$
整数取整用右侧离 $kh-N$ 仅 $O(1/q)$。对 $k>p+1$ 只需同一 $k=p+1$ 下界。每份 $w_\beta$ 的指数逐坐标至多为 $u\beta$。若 $|m|\ge h+(b-1)(h-1)$，必有一块余量至少 $h$，故存在 $\beta\le m$，$w_\beta\mid x^\gamma$。由 (2) 在 $k\ge p$ 成立。

再取 $k\ge p+1$。将 $x^\gamma$ 的每个可用首项视为顶点，两不同首项乘积仍整除 $x^\gamma$ 时连边。一条边即一份 Koszul 关系，故只需证连通。此时
$$
               |m|\ge 2h+1+(b-1)(h-1).
$$
先看所有 $\beta\le m$ 的顶点。至少两块有可用顶点时，任两块间的所有边都在。只有一块有顶点时，该块余量至少 $2h+1$。在 $\beta$ 间逐单位移动可连通，且一次移动的两端 $\beta,\beta'$ 有 $|\max(\beta,\beta')|=h+1$。在 $m-\max(\beta,\beta')$ 下还可挑一份总重 $h$ 的首项，以它作中点用两条边替代一次移动。遇同点省略该步。

对真实可用而不在上述子图的首项，扣去该项指数后各 $m_i$ 最多减少 $\beta_i$，总余量仍够再取一份子图顶点。故真实图连通。此步处理 $d$ 不是 $h$ 的倍数时的额外顶点。

一般 $F$ 用有限投影下分次截面模的固定有限齐次表示 $P_1\to P_0\to F_\bullet\to0$。先由 $P_0$ 得第一式。中间关系提到 $P_0$ 后，其乘积从 $P_1$ 来，利用 $P_1$ 的第一式减去一份关系，即得到 $P_0$ 中的零乘积。自由模已证中间正合。最后放宽 $W$ 到 $V$，将所有额外首项的系数由第一式写成 $W$ 的倍数，用 Koszul 交换把这些首项逐个消去即可。

## 三　只需要这两项正合性的原因

令 $M=\ker(V\otimes\mathcal O_X\to L^d)$，$Q=M|_B/\mathcal O_B f$，$f$ 定义 $B$。对固定 $E$、$i\ge0$、$l=1,2$，考察
$$
                     H^b(X,E(ld)\otimes\wedge^i M),\qquad b>0.
$$
由评价序列外幂
$$
 0\to E(ld)\otimes\wedge^i M\to E(ld)\otimes\wedge^i V
   \to E((l+1)d)\otimes\wedge^{i-1} M\to0
$$
及正扭的高阶消失，$i<b$ 时该群为零。$i=b$ 时，把 $b$ 降至 1 后正是 (3) 第一式 $k=l+b$ 的余核。$i=b+1$ 时是第二式 $k=l+b+1$ 的中间同调。这里及下文只取有界的 $i,b$，$d$ 一致可取。

因此只要
$$
               b\ge\max(1,p-2),\qquad 0\le j\le b+1,
$$
就有
$$
           H^b(B,E|_B(2B)\otimes\wedge^j Q)=0.                      \tag{4}
$$
先换成 $M|_B$，限制列中所需的两群为 $(b,l=2,i=j)$、$(b+1,l=1,i=j)$，均由上段消失。再用 $0\to\wedge^{j-1}Q\to\wedge^j M|_B\to\wedge^j Q\to0$，降 $j$ 升 $b$ 即得 (4)。必要时不断上升至超过纤维维数。

## 四　绝对微分

在可数代数闭定义域 $k_0\subset\mathbb C$ 上定义全部固定数据，以 $\mathbb P(V)$ 的泛点解释很一般成员。只需证明
$$
 H^s(X,\ker(\Omega^i_{X/\mathbb Q}\to\Omega^i_{B/\mathbb Q}))=0
      \quad\bigl(s\le p+1,\ s+i\le2p+1\bigr).                    \tag{5}
$$
$B$ 上的层沿闭嵌入推前。对式 (1) 的两项总次数 $2a,2a+1$、形式次数 $i\ge a$，此界均成立。

先取 $K=k_0(\mathbb P(V))$ 上泛纤维对 $k_0$ 的形式。与 JetCriteria/06 第三节相同，按 $X$ 槽的微分数过滤，令 $V'=V/\mathbb C f$。在扩标量后每份分次是一个固定 $F=\Omega_X^{i-j}$ 乘
$$
   \mathcal O_X\otimes\wedge^j(V')^\vee
                   \longrightarrow\mathcal O_B\otimes\wedge^j Q^\vee .
$$
这是因为泛点的微分是总空间微分的局部化，且关联总空间是 $X$ 上的射影丛。每份分次满射，其核在 $j>0$ 时是
$$
 0\to\mathcal O_X(-B)\otimes\wedge^j (V')^\vee
   \to D_j\to\mathcal O_B(-B)\otimes\wedge^{j-1}Q^\vee\to0.         \tag{6}
$$
$j=0$ 只剩左端。负扭使左端张量 $F$ 的 $s<n$ 次消失。右端张量 $F$ 的 $s<n-1$ 次由 (4) 对偶得到，因为
$$
           b=n-1-s\ge\max(1,p-2),\qquad j-1\le i-1\le b+1.
$$
所用 $E=K_X\otimes F^\vee$。

唯一边界是 $p=2,s=3=n-1,i\le2$。此时仅需证 (6) 连接在 $H^3$ 上单射。它是先包含到 $\mathcal O_B\otimes\wedge^j(V')^\vee$ 再用通常限制的连接。对偶后为
$$
 H^0(X,E(B))\otimes\wedge^j V'\longrightarrow
                  H^0(B,E|_B(2B)\otimes\wedge^{j-1}Q)
$$
满射。用 $j\le2$ 和 (3) 先得 $H^1(X,E(d)\otimes\wedge^i M)=0$ 对 $i=j,j-1$ 成立。因而与求值收缩到 $\wedge^{j-1} M$ 再限制到 $B$ 的两步都满，最后到 $\wedge^{j-1}Q$ 由 (4) 满。复合经过 $\wedge^j V'$，因为 $f$ 在 $B$ 上既求值为零也在 $Q$ 中为零。

加回 $\Omega^1_{k_0/\mathbb Q}$、$\Omega^1_{\mathbb C/K}$ 的常微分。传递序列左端单射，外幂过滤每份只把上述形式次数降低，两个常方向同次映射为恒等。由 (5) 的范围对降低次数封闭，得到真正的绝对结论。取截断复形的长正合列得 (1)。

## 五　与一般子系统的区别

本页使用的只是 (3)，并未证明对全部很小维数的子系有 (5)。用同一评价核计算也可将第 1249 份在 $(q,a)=(p,p),(p,p+1)$ 的单射移至任意包含 $W$ 的子系，那里直接以 $b=n-1-p=p-1$ 代入 (4)。两条途径都不能把支配族的一般性丢掉。
