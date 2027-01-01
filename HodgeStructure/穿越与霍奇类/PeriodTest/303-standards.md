# 303　去掉辅助截面的全部幂假设，单独的平方检测标准猜想

工作手证。对任意偶维 $X^n$，$n\ge2$，只保留 [300](./300-balance.md) 的解消和弱分解中心表 $\mathcal C$，不再加入 296 的辅助超平面截面。按 300–302 取 $d=2m+1$，$E$ 一张很一般椭圆曲线。$\mathsf B$ 表示硬 Lefschetz 标准猜想，$v(X)$ 表示完整中次体积的代数性。

可以取两张光滑连通、单连通、余切丰沛的奇维簇 $S_0^d,S^e$，$e>d$。有
$$
\begin{aligned}
 \mathcal H(S)&\ \Longleftrightarrow\
            \mathcal H(\mathcal C)\ \land\ \mathsf B(X),\\
 \mathcal H(S,E)&\ \Longleftrightarrow\
            \mathcal H(\mathcal C)\ \land\ \mathsf B(X)\ \land\ v(X)\\
                 &\ \Longleftrightarrow\
                    \mathcal H(S)\ \land\ \mathrm{HC}^{m+1}(S\times E).
                                                                    \tag{1}
\end{aligned}
$$
特别若中心的全部混合幂已知，$\mathcal H(S)$ 的这项检验只需 $\mathrm{HC}^d(S^2)$。更精确地，在**不假设中心的猜想**时，在 $S_0^2$ 及 $S^2$ 各有一枚指定余维 $d$ 的有理霍奇类，其代数性各自等价于 $\mathsf B(F)$。在 $S_0\times E$ 及 $S\times E$ 各有一枚指定余维 $m+1$ 的有理霍奇类，其代数性各自等价于 $\mathsf B(F)\land v(F)$。

## 一　标准猜想在吹起两侧的实际传递

若某光滑射影 $Z^l$ 的 $H^i(Z)$，$i\le l$，已有一枚处于纯双次数 $(i,i)$ 的代数非退化双向量 $b$，则与乘上 $h^{l-i}$ 的合成 $b h^{l-i}$ 在第 $i$ 次可逆。由特征多项式，其逆在该次上为有理多项式 $P(b h^{l-i})$。于是 $P(b h^{l-i})b$ 给所需的纯逆。因最右端 $b$ 已纯，常数项不会带入其它次数。

若 $\mathsf B(Z)$ 成立，则各次均有实际的极化逆双向量。低次先用 Lefschetz 逆及正向乘法取各级本原正交投影，分别按 Hodge–Riemann 对应的正负号校正，再合成；高次沿 Lefschetz 的正向同构送上去。这些都是代数操作。细节见主册 925 第一节。若在给定次数上有一份实际满射
$$
                     \bigoplus H^{i-2j}(Z_j)(-j)\to H^i(W)
$$
且各源满足 $\mathsf B$，则在同一权下用直和极化的逆双向量沿两侧推出，在 $H^i(W)$ 给非退化双向量。非退化性来自满射的对偶嵌入和极化在子霍奇结构上仍非退化。若 Tate 扭转改变符号，先在有理组合内调好各项极化的号。

对吹起，正向用全部原簇及中心的位置，反向到原簇只用吹起推前满射。由此如果 $\mathcal H(\mathcal C)$，则沿弱分解有
$$
                     \mathsf B(F)\Longleftrightarrow\mathsf B(X),
        \qquad v(F)\Longleftrightarrow v(X).
$$
后一个结论就是 296 (1)，无需用那一页的额外截面。

## 二　两张指定簇

对 [302](./302-spread-middle.md) 的 $X_1$，逐字施行 [298](./298-elliptic-source.md) 第二节的后两步得到 $S_0$。主册 1460 以及泛有限投影给出真实双向取回，在已选次数上不涉及任何未证的代数左逆。按 [299](./299-single-elliptic.md) 第一节把 $\mathcal L$ 换为 $\mathcal C$，再取 $S$，仍有从 $X_1$ 到 $S$ 的实际箭头及左逆。若表为空，乘积取点。

把 302 的 $P,J$ 各自沿这些箭头送出。凡是由这些箭头得到的指定张量，可以按实际左逆取回。因此 302 (1) 与 [301](./301-variance.md) (1) 直接给本页两份指定张量的精确检验。此处不需要 298 首次切片上曾用过的左逆，只在 $X_1$ **以后**用左逆。$\mathcal H(S)$ 又能取回 $\mathcal H(\mathcal C)$。这些结论给出 (1) 的全部必要性。

反向在 $\mathcal H(\mathcal C)$ 及 $\mathsf B(X)$ 下，第一节及 301 得 $\Lambda^{\otimes2}$ 代数。$X_1$ 上，正部的张量始终只从中心的各位置及 Tate 项取得。$D$ 的各位置要出现偶数次，因为椭圆一次的独立 $\mathrm{SL}_2$。故其张量只用 $\Lambda^{\otimes2}$ 与椭圆逆交型即可。各次新部同 298 用辛群单值逐次处理。因此得到 $\mathcal H(S_0,\mathcal C)$，再得到 $\mathcal H(S)$。若还有 $v(X)$，则 301 的单份 $\Lambda$ 已可实现，加入任意多外部 $E$ 后同理。

## 三　实际支撑的解释

在 $S_0$ 或 $S$ 上，与 $U=H^1(E)$ 的第 $d$ 次扭转态射空间仍只一维。由 [299](./299-single-elliptic.md) 第二节的最低权论证，指定混合张量的代数性亦即该二维 $D$ 具有余级 $m$ 的几何支撑。不需假定 $\mathcal H(S)$ 即可作这一解释。特别，中心的全部混合幂若已知，只要这**一份**几何支撑存在，便能同时取回 $\mathsf B(X)$ 和 $v(X)$。如果 $\mathsf B(X)$ 或 $v(X)$ 在原问题中未知，本页没有无条件构造这份支撑。
