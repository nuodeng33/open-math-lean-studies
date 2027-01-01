# 双数上的约化箭头泛秩一已足以取回真实循环

**工作手证，待独核。** $X$ 光滑连通复射影，$P$ 为 $X[t]/t^2$ 上任意秩实际丛，$N$ 是其全局自同态。写 $E=P/tP,\ n=N\bmod t$。对所有 $p\ge1$，有
$$
 \boxed{\qquad \operatorname{rk}_{\rm gen} n\le1
       \quad\Longrightarrow\quad
       [t]\,C_p(P,N)\in A^p_\mathbb C(X).\qquad}                    \tag{1}
$$
允许有秩跳，既不假设 $N^2=0$ 于全厚度，也不要求 $E$ 分裂成线丛。若目标贝蒂有理，证明将给有限张真循环表，可在其中解有理线性方程。反向任何复代数方向都可用 $n=0$ 实现，故 (1) 的可达集合是精确的。

更具体地，若 $n^2=0$ 且泛秩一，则在一份光滑射影双有理修改后，所需循环除去修改上的**除子乘积**，至多还需一份秩 $\le \operatorname{rk}E-2$ 的普通丛上的全纯自同态插入迹。后者为广义特征子丛的普通陈特征加权和。若 $\operatorname{rk}E=3$，这一项至多再用一条线丛。注意从修改上推回的除子乘积未必是 $X$ 上除子乘积。

## 1　开始的旗与一枚中间箭头

若 $n=0$，直接用主册 1332。若 $\operatorname{tr} n$ 是非零常数，则 $n^2=(\operatorname{tr}n)n$，先按不同特征值分裂，分别扣常数，亦只需主册 1332。因此设 $n^2=0$ 且泛秩一。

把泛点上的 $\operatorname{im}n\subset\ker n$ 取到相对旗丛作图闭包再射影解消。在这份修改上有子丛
$$
           L\subset K\subset E,\quad H=K/L,\quad M=E/K ,
$$
$L,M$ 是线丛，$n$ 经由一枚非零全纯箭头 $f:M\to L$ 因子分解。沿后续任一修改仍用这些记号。读数按通常微分与拉回相容，最后可按次数一推回。

选光滑分裂 $E=L\oplus H\oplus M$，再选 $P$ 的光滑双数分裂。写
$$
 \bar\partial_P=\bar\partial_E+t\beta,\qquad
 \bar\partial_E=\begin{pmatrix}
 \bar\partial_L&u&w\\0&\bar\partial_H&v\\0&0&\bar\partial_M
 \end{pmatrix},\qquad
 N=n+tT,\qquad
 T=\begin{pmatrix}*&*&*\\ A&D&*\\ C&B&*\end{pmatrix}.
$$
矩阵 $n$ 只有 $(1,3)$ 位置的 $f$。一阶方程是
$$
           \bar\partial_E\beta=0,\qquad
           \bar\partial_E T=n\beta-\beta n .
$$
下文 $\bar\partial$ 对分块箭头单独作用。由 $(3,1)$ 项知 $C$ 全纯。若 $C\ne0$，$fC$ 为非零常数。此时 $W=nT+Tn$ 是 $E$ 上全纯自同态，来自 $N^2=tW$。它与 $n$ 交换，在原旗的三份分次上分别是 $fC,0,Cf$。按广义特征子丛分解 $E$，得秩二的一份及秩差二的另一份。$n$ 只在秩二的一份上非零。

在这里可按这两份分别计算。确实，$n$ 及 $E$ 的全纯结构分块对角，$\beta$、$T$ 的两个对角块各自满足同型一阶方程，故给相应双数丛与自同态。选择分块对角联络后，一阶插入迹只读取这两份对角变化。$n=0$ 的一份由主册 1332。另一份秩二既可用 rank-slope-II 的临界公式，也可用下面第 4 节的线丛计算，仅有 $L,M$ 两项，$T_{ML}=C$ 与 $f$ 是相反的两条线丛箭头。

以下设 $C=0$。由 $(2,1),(3,2),(2,2)$ 项分别得
$$
              \bar\partial A=\bar\partial B=0,\qquad
                        \bar\partial D=A u-v B .                   \tag{2}
$$
$D$ 目前只是一枚光滑箭头。下面不把它直接当作代数自同态。

## 2　顺着 $A$ 逐项延伸，再从 $B$ 反向延伸

从 $H_0=0$ 开始。若 $A\ne0$，对其泛像作光滑射影修改，得到线子丛 $H_1\subset H$ 包含 $A$ 的像。归纳设已得 $H_1\subset\cdots\subset H_i$，每一步商为线丛，且 $D H_{j-1}\subset H_j$。只要 $B H_i=0$，就有全纯箭头
$$
                         H_i/H_{i-1}\to H/H_i
$$
由 $D$ 诱导。确实 (2) 在 $H_i$ 上取值于 $H_i$，取商后其 $\bar\partial$ 消失。由 GAGA 这是代数箭头，故可再取泛像并作修改。若箭头为零，则 $H_i$ 已被 $D$ 保持。若始终不遇 $B$，有限步后得到一枚 $D$ 保持的 $H_s\subseteq\ker B$。$A=0$ 时取 $s=0$。若遇到 $B H_i\ne0$，转到第 3 节。

在不相遇的情形，从 $J_0=H$ 反向开始。$B\ne0$ 时取其泛核作修改，得 $J_1$，商为线丛，$H_s\subset J_1$。若已得 $J_i$，满足 $H_s\subseteq J_i\subseteq\ker B$，$D J_i\subseteq J_{i-1}$，则
$$
                       J_i\longrightarrow J_{i-1}/J_i
$$
由 $D$ 给出，仍为全纯，理由与上段相同。若非零，取泛核作下一份 $J_{i+1}$；因 $DH_s\subseteq H_s$，仍含 $H_s$。箭头为零时停在 $J_t$，它被 $D$ 保持。$B=0$ 时取 $t=0$。所有修改都只沿全纯箭头取图，未沿任意光滑截面作代数解消。

于是得到合并的旗
$$
     L;\quad H_1,\ldots,H_s/H_{s-1};\quad
     V=J_t/H_s;\quad J_{t-1}/J_t,\ldots,H/J_1;\quad M .
$$
分号在此只分隔相邻的分次组，退化零项略去。除 $V$ 外每项都是线丛，$D$ 在 $V$ 上诱导全纯自同态，因为 (2) 取商为零。选择适配的光滑分裂，在 $T$ 的严格下三角位置，只有相邻线丛间的全纯箭头可能非零。具体是开头的 $A$、顺推的 $D$、逆推的 $D$ 和末端的 $B$。没有跨越 $V$ 或进出 $V$ 的严格下三角项。

## 3　两端相遇的情形

设第一次 $B H_i\ne0$。有一条线丛闭链
$$
        L\xrightarrow A H_1\longrightarrow H_2/H_1\longrightarrow
        \cdots\longrightarrow H_i/H_{i-1}\xrightarrow B M
                                  \xrightarrow f L .
$$
每份箭头都非零，合成便是线丛上的非零常数。因此每一份都是全局同构，特别 $H_i/H_{i-1}\to M$ 处处同构。

此处需调整一次原来的光滑分裂。把 $M$ 的提升改动一枚光滑箭头 $\xi:M\to H$，则 $D$ 改为 $D-\xi B$，$A,B$ 不变，因 $C=0$。原来 $D:H_i\to H/H_i$ 经由 $H_i/H_{i-1}$ 因子分解。用上一段的 $B$ 同构，从 $M$ 光滑提起这份商值，就能使新的 $D H_i\subset H_i$。再将 (2) 限于 $H_i$，左侧取值于 $H_i$，故 $v(M)\subset H_i$，因 $B(H_i)=M$。这两个条件都在新分裂下使用。

在 $H$ 中取 $H_i$ 的光滑补，要求补包含于 $\ker B$。这是可行的，因为 $\ker B\to H/H_i$ 满射。记 $V=H/H_i$。在此补上取 (2) 的商，得 $D$ 的 $(V,V)$ 块是全纯自同态。具体地，用 $H_i\subset H$ 的两块矩阵，因 $D_{V,H_i}=0$ 且 $B|_{\rm 补}=0$，(2) 的下对角式正是该块的 $\bar\partial$ 为零。

计算时把 $V$ 放在 $H_i/H_{i-1}$ 与 $M$ 之间。下三角的 $B$ 跨过了 $V$。但是 $\bar\partial_E$ 中从 $M$ 到 $V$ 的分量为零，由 $v(M)\subset H_i$。故计算从 $M$ 到 $H_i/H_{i-1}$ 的曲率及其幂时，不会有经过 $V$ 的项。从 $H_i/H_{i-1}$ 到 $M$ 的反向位置仍可按一对相邻线丛处理。

## 4　余下的线丛箭头逐项取迹

在上面的分次上取 Chern 联络的 $(1,0)$ 部分直和 $\nabla$。记 $F=[\nabla,\bar\partial_E]$，严格下三角为零。除 $V$ 外各分次以 $L_j$ 记，对角曲率为 $F_j$。设 $\rho$ 是 $\bar\partial_E$ 在最终分裂中的严格上三角部分。取如下线丛箭头表，每一项均为一枚全纯箭头 $s:L_i\to L_j$，配一枚反向 $(0,1)$ 形式 $\gamma_s$。

* 对 $n$ 的唯一分量 $f:M\to L$，取 $\gamma_f=\beta_{ML}$。
* 对 $T$ 的每个非零严格下三角分量 $s=T_{ji}$，取 $\gamma_s=\rho_{ij}$。

各 $\gamma_s$ 都是 $\bar\partial$ 闭。第一项来自 $\bar\partial_E\beta=0$ 的最左下位置。第二项来自 $\bar\partial_E^2=0$ 的相邻位置，第 3 节唯一跨位的 $B$ 也因 $\rho_{V,M}=0$ 成立。写 $A_j=T_{jj}$。由 $\bar\partial_E T=n\beta-\beta n$ 的对角项，恰得
$$
          \bar\partial A_j=\sum_{\operatorname{head}(s)=j}s\gamma_s
                                    -\sum_{\operatorname{tail}(s)=j}s\gamma_s .
                                                                    \tag{3}
$$

计算一阶插入迹的 $p!$ 倍。$\operatorname{Tr}(TF^p)$ 的对角部分为
$$
         \operatorname{Tr}(D_{VV} F_V^p)+\sum_j A_jF_j^p .
$$
每个下三角分量 $s=T_{ji}$ 贡献
$$
                     s[\nabla,\gamma_s]\,
                              \sum_{k+\ell=p-1}F_i^k F_j^\ell ,
$$
因为反向的 $F^p$ 项只跨一步，跨过 $V$ 的情况已经排除额外路径。其余的
$\sum_{k+\ell=p-1}\operatorname{Tr}(n F^k[\nabla,\beta]F^\ell)$
只使用 $[\nabla,\beta]$ 最左下的位置，两旁只能取对角块。因此恰好补入 $s=f$ 的同一公式。

除全纯的 $D_{VV}$ 项外，这正是[线丛分裂的积分公式](./split-lines.md)及所需的全部对角关系 (3)。逐项对 $s\gamma_s$ 作谐和分解，$d\log$ 留数只按零除子的各不可约分量付常数，平滑修正由 (3) 消去。故这些项都在修改上的除子乘积张成内。$D_{VV}$ 的读数是普通丛上广义特征子丛的陈特征加权和。沿全部修改推回即可证明 (1)。

本论证用的是**约化箭头的泛秩**，不限制整个双数层的幂零阶。反过来，任意第一项若超出复代数张成，则约化箭头在扣掉各广义特征值后，必有至少一块的泛秩达到二。
