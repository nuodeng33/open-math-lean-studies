# 同时移动所有私有位置，再固定任意一批没有私有位置的符号

接 [151](./sum-cm-width.md) 第二节的覆盖假设。写 $I_i=I_{f_i}$。令
$$
  U_i=I_i\setminus\bigcup_{j\ne i} I_j,\quad
  B=\{i:U_i\ne\emptyset\},\quad W=\coprod_{i\in B}U_i,\quad
  J=W\cup\left([n]\setminus\bigcup_{i\in B} I_i\right).
$$
数各输入标号被覆盖的次数得
$$
        |W|\ge 2n-2rk\ge 2k+2,\qquad |U_i|\le k .
$$
因此 $|B|\ge3$，且至少两个 $U_i$ 大小不低于二。否则 $|W|\le k+2r-1\le2k-1$。在 $J$ 内，任何 $i\in B$ 的支撑恰为 $U_i$，且和其它所有支撑不相交。若 $i\notin B$，它在 $J$ 内只读 $J\setminus W$ 中的一部分，但可与其它此类位置的支撑重叠。

记 $\pi:\Gamma\twoheadrightarrow S_n$ 的核为 $N$，$H=\pi^{-1}A(J)$。本页证明有正规子群 $P\trianglelefteq H$，映满 $A(J)$，且满足下列两件事。

1. 对任意 $g\in\Gamma$ 及 $i\in B$，$f_i(gp)$ 在 $p\in P$ 上只看 $\pi(p)|_{U_i}$。

2. 任给 $C\subseteq [2r]\setminus B$，置 $Z=J\setminus\bigcup_{j\in C} I_j$。可在 $P$ 内提升任意 $\sigma\in A(Z)$，使所取提升同时逐项固定所有 $f_j,\ j\in C$。

## 一　只对至少一端有私有标号的对子作商

按 [145 第一节](./sum-cm-lift.md)，对每个 $i$ 有
$$
       H_i=\pi^{-1}A(J\setminus I_i),\qquad
       K_i=\ker(H_i\to S(Nf_i)),\qquad B_i=K_i\cap N .
$$
这里 $S(Nf_i)$ 表示 $N f_i$ 上的置换群。先在 $\pi^{-1}A([n]\setminus I_i)$ 应用原文的 Babai 引理，再限制到 $H_i$，得 $H_i=N K_i$ 与 $[K_i,N]\subset B_i$。此步对 $i\notin B$ 同样成立。

对 $i\ne j$ 且至少一端在 $B$ 的对子，$(J\setminus I_i)\cup(J\setminus I_j)=J$。其交有至少两个元素，因为 $|J|\ge 2k+2$。每个集合至少 $k+2$ 个元素，故由 145 第二节的同一论证，$B_iB_j$ 在 $H$ 正规，且
$$
          H/(B_i B_j)=(N/(B_iB_j))\times A^*_{ij},
                  \qquad A^*_{ij}\simeq A(J).
$$
这里的截面选取同时包含 $K_i,K_j$ 的像，用的仍是大交错群的唯一局部截面和 Carmichael 关系。

在 $H$ 中取所有这些 $A^*_{ij}$ 的原像之交 $P$。每份都是映满 $A(J)$ 的正规子群，任两份的交含交换子，故 $P$ 仍然满射。

## 二　私有项下降，余项按需逐个固定

固定 $i\in B$，此时每个 $j\ne i$ 均已和它配对。由 $\sum f_j=0$，仍有
$$
                    e_i\prod_{j\ne i}(1-e_j) f_i=0 ,
$$
$e_j$ 是 $B_j$ 的平均。按 145 第三节，$\bigcap_{j\ne i}B_iB_j$ 固定 $f_i$。任一 $p\in P$ 若投影在 $U_i$ 上逐点恒等，就有 $\pi(p)\in A(J\setminus I_i)$，故与同投影的 $z\in K_i$ 在每份相应双商中相等。证得性质 1。

对性质 2，取 $H_Z=\pi^{-1}A(Z)$。$P\cap H_Z$ 与各 $K_j\cap H_Z$（$j\in C$）均在 $H_Z$ 中正规，且分别映满 $A(Z)$。因为 $Z\supseteq W$，该交错群等于其交换子群。再用正规子群交保持满射，得
$$
            \pi\left(P\cap H_Z\cap\bigcap_{j\in C}K_j\right)=A(Z).
$$
每个这样的提升逐个固定所求函数。

此处不要求 $i\notin B$ 的函数都能在 $P$ 上下降为普通置换的函数。我们只会在需要时固定其中明确选出的一批。
