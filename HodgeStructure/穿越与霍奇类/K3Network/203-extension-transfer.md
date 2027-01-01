# 只用闭层的自同态代数和一次扩张来检查二层转移

接 [202](./202-ordinary-transfer.md)，原簇 $X$ 光滑连通复射影。记 $F=P_1$，把 $P_2$ 看成普通自扩张
$$
        0\longrightarrow F\xrightarrow i E\xrightarrow q F
                       \longrightarrow0,\qquad w=i q .
$$
取 $A=\operatorname{End}_X F$，$T=\operatorname{Ext}^1_X(F,F)$，扩张类 $\theta\in T$。记 $a\theta$ 为沿 $a$ 推出，$\theta a$ 为拉回。令
$$
 H=\{a\in A:a\theta=\theta a\},\qquad
 J=\{a\in A:a\theta=\theta a=0\},\qquad
 B=q\operatorname{End}_X(E)i .
$$
这里 $H$ 是有限维代数，$B\subset J$ 均为其双边理想。本页给任一表示在固定 $E$ 下的有限上界和充分条件。

## 一　两个线性障碍

与 $w$ 交换的 $E$ 自同态恰为两端用同一自同态的扩张自映射。它在 $F$ 上的取值恰为 $H$，由推出与拉回扩张等价得出。因而 $B$ 对 $H$ 的左右乘法稳定。显然 $B\subset J$，因为 $a=q C i$ 同时可经 $q$ 提起且可从 $i$ 延拓。

对 $a\in J$，任选 $h:F\to E$ 使 $q h=a$，因 $\theta a=0$ 可取。则 $h\theta\in\operatorname{Ext}^1_X(F,E)$ 经 $q$ 后为 $a\theta=0$，故存在 $\zeta\in T$ 满足 $i\zeta=h\theta$。所有选择形成的剩余量
$$
                   \eta(a)=[\zeta]\in T/(A\theta+\theta A)
$$
是良定线性映射。固定 $h$ 时，由 $\operatorname{Hom}(F,-)$ 的长正合列，$\zeta$ 的不定性是 $\theta A$。将 $h$ 改为 $h+i b$ 可将 $\zeta$ 改为 $\zeta+b\theta$。特别
$$
                              \ker\eta=B .
$$
确实若 $a=qCi$ 可直接选 $h=Ci$，这时 $h\theta=0$。反向若 $\eta(a)=0$，改动 $h$ 后可使 $h\theta=0$，于是由 $\operatorname{Hom}(-,E)$ 的长正合列得 $h=Ci$，如需的那样。

## 二　有限上界

记 $\overline{C}_p$ 为 $[w]C_p(P_2,M)$ 模复代数张成的像。它只依赖 $M$ 的闭层值 $a\in H$，因同闭层值的差为 $w$ 乘一份普通自同态，按 202 式 (3) 只给代数方向。因此 $\overline C_p$ 是 $H$ 上的线性映射。它消去 $B$ 及所有交换子，由 202 即得。

它也消去 $H$ 的每份幂等元。若 $a^2=a$，取其任意提升 $M$，有 $(M^2-M)^2=0$，故可换为 $3M^2-2M^3$ 得幂等提升。相应读数只是一个直和项的普通陈特征沿 $w$ 的一次系数，该系数为零。具体在光滑双数平凡化上，把全纯结构写为 $\bar\partial_0+w\beta$，取闭层的 Chern 联络重复。陈形式的一次项是
$$
        \operatorname{tr}([\nabla^{1,0},\beta] F_0^{p-1})/(p-1)!,
$$
其中 $F_0$ 为闭层曲率，$p\ge1$。由 Bianchi 等式它是 $\partial$ 正合的，且是 $\bar\partial$ 闭的，故由紧 Kähler 簇的 $\partial\bar\partial$ 引理得零。$p=0$ 直接由秩得出。

记 $R=\operatorname{rad}H$ 为 Jacobson 根基，$C$ 为 $H$ 的全部交换子及幂等元的**线性张成**。由有限维代数的半单分解及幂零理想上的幂等提升，有 $H=R+C$。也可对一份提升 $x$ 反复作 $3x^2-2x^3$ 直到幂等。于是
$$
 \dim\operatorname{im}\overline C_p
    \le \dim H/(B+C)
    \le \dim R\theta+\dim\eta(R\cap J)
    \le \dim R\theta+\dim T/(A\theta+\theta A).                     \tag{1}
$$
中间不等式用 $R\to T,\ a\mapsto a\theta$ 的核是 $R\cap J$，而其在模 $B$ 后的像维数等于 $\dim\eta(R\cap J)$。上界对共同的所有 $p$ 也成立，即先将各 $\overline C_p$ 合为一张直和映射再取秩。若具体的 $a\in B+C$，在解出线性组合后，逐项用普通丛和 [202](./202-ordinary-transfer.md) 就给出实际循环。

特别，若 $R\theta=0$ 且 $T=A\theta+\theta A$，则此二层输入的全部一次方向均代数。一般情形即使知道 $a\theta=\theta a=0$，也还有 $\eta(a)$ 这份有限计算，不能直接选取 (2) 所需的普通自同态。本页没有假设 $F$ 半稳定，也没有证明 179 的输入一定通过上述线性方程。
