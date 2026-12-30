# 真正出现的奇异除子与最小阿贝尔来源

[上一份](./05-support.md)第二节的普通上同调消失并不要求各个实二次域不同。把它用在[已经能达到级差的同域两参数](../RealPairs/03-support.md)，反而强迫出现几何见证。下文先给只用秩六已知结果的自身情形，再给两参数情形。同态与投影的等式均在有理上同调上理解。

## 1　一个参数，同一张曲面的平方

取一张实乘法域为 $E=\mathbb Q(\sqrt d)$ 的秩六 K3，采用[模型](../RealPairs/01-model.md)，单个参数有满 Hodge 群。记 $T=T(S)$，令 $R=m_{\sqrt d}$。在 $T\otimes T$ 上取
$$
             \pi_\pm=\tfrac12(1\pm\tau)\ \tfrac12(1-R\otimes R/d),
$$
其中 $\tau$ 交换两个位置。记像为 $M_\pm$。这两个投影的真实代数性由 [Floccari 定理 5.11](https://arxiv.org/pdf/2501.02315#page=26) 即得。二者分别为交叉两处的对称和反对称副本。每一份在复化后都是
$\operatorname{Sym}^2P\otimes\operatorname{Sym}^2Q$，绝对不可约。维数九，扭转一次后 Hodge 数为 $(3,3,3)$。

**存在性。** 给定任一符号，存在约化不可约除子 $D\subset S\times S$。它真正依赖两张曲面。在其任一光滑射影解消 $\nu:\widetilde D\to D$ 上，$H^2(\widetilde D)$ 含一份 $M_\pm(1)$，与 $\nu^*H^2(D)$ 交为零。它由一个阿贝尔四维簇 $A$ 的 $H^2$ 经一份实际代数对应送来。$\widetilde D$ 至少有三枚不来自普通上同调的全纯二式，$D$ 不能只有有理奇点。对阿贝尔簇二次来源，维数四必需且足够；任意能供应这份结构的阿贝尔簇都含 $A$ 作为等源因子。

证明。取 $A$ 为[实二次模型中](../RealPairs/01-model.md)的四维簇。写 $U=P\otimes Q$，则 $H^1(A)$ 扩域为 $U\otimes L$，重数空间 $\dim L=2$。于是
$$
 \operatorname{Sym}^2P\otimes\operatorname{Sym}^2Q\otimes\bigwedge^2L
    \ \subset\ \operatorname{Sym}^2 U\otimes\bigwedge^2 L
    \ \subset\ H^2(A) .
$$
因此单一的 $A$ 即足够，不需使用 $A^2$。由 Floccari 定理 3.5、5.11，所有幂上的普通霍奇结论及从 $S$ 到其 Kuga–Satake 幂的代数分裂都可用。所以 $H^2(A)$ 到 $M_\pm(1)$ 的非零有理 Hodge 态射可由一份
$$
                     \Gamma\in\mathrm{CH}^{5}(A\times S^2)_\mathbb Q
$$
给出。具体地，先将目标经分裂送入 $A$ 的若干幂。此时态射经 Poincaré 对偶成为阿贝尔簇幂上的霍奇类。再沿代数左逆返回即可。这个自身结果不依赖第 615 份或八维 K3 预印本。

## 2　两个独立参数

现在取同域两个独立参数 $i,j$，令 $X=S_i\times S_j$。将 $R_i,R_j$ 代入
$$
              \pi=\tfrac12(1-R_i\otimes R_j/d)
$$
得到维数十八的有理不可约像 $M$。扩域后是
$\operatorname{Sym}^2P_i\otimes\operatorname{Sym}^2Q_j$
与
$\operatorname{Sym}^2P_j\otimes\operatorname{Sym}^2Q_i$
之和。扭转一次后 Hodge 数为 $(6,6,6)$。

**存在性。** 采用[两地点重排](../RealPairs/02-switch.md)两条几何路径之一，上一节的除子结论同样成立，$M_\pm$ 换为 $M$，全纯二式的下界由三改为六。所需的二次来源是一个指定的简单阿贝尔八维簇 $B_{ij}$。最低阿贝尔维数恰为八。

证明。沿用前一节外平方的同一公式，对 $U=Z_{ij}$ 及其共轭分别应用，把自由的两个 $U$ 槽送入 $H^2(B_{ij})$。反向取出这两槽是代数操作。先拉回加法图，再用一次 Hodge 自同态将两位置分别读到两个不同的重数副本；交替的重数因子因而给非零读数。输入对称的 $U$ 两槽恰包含所需最高权。

[两次重排式 (2)](../RealPairs/02-switch.md)将这一部分送入 $X_i^{\otimes 2}\otimes X_j^{\otimes 2}$。由[完整重数论证](../RealPairs/03-support.md)，可以选到与两张真实曲面超越嵌入相配的副本。再用曲面的代数左逆。扩域后至少得到一份非零映射，故其所用有理代数对应至少有一份在有理不可约目标上非零，记为
$$
                    \Gamma\in\mathrm{CH}^{9}(B_{ij}\times X)_\mathbb Q .
$$

两节的最低维数均来自[任意阿贝尔来源的宽度计算](../RealPairs/04-budget.md)。同一参数时在两侧分别取 $P_i,Q_i$，所迫使的一次模就是 $X_i=P_iQ_i$；两个参数时是 $Z_{ij}$。相应的有理简单因子分别为 $A_i$ 和 $B_{ij}$。这一下界不要求代数循环先存在。

## 3　从对应选出一枚真除子

两种情形记目标四维簇为 $X$，选定的有理不可约像统记为 $M$，阿贝尔来源为 $B$。把 $\Gamma$ 写成不可约循环的有理线性组合，取一枚在 $M$ 上投影非零的不可约三维分量 $W\subset B\times X$。若其到 $X$ 的像维数至多二，推前只能给 Hodge 余维至少二的部分，投不到 $M$。故像正是一枚不可约除子 $D$，取约化结构。若漏掉任何一个曲面，则在另一个曲面上余维一支撑无法投到其超越部分，仍矛盾。

对预先给定的 $D$ 的任一光滑射影解消，消解 $W$ 到它的有理映射，得到一份光滑射影 $W'$ 及态射
$$
                B\xleftarrow{a} W'\xrightarrow{b}\widetilde D
                        \xrightarrow{\iota\nu}X .
$$
$b$ 泛有限。复合 $\pi_M(\iota\nu)_* b_* a^*$ 在二次来源上非零，因而满到 $M(1)$。在 $H^2(B)$ 里上述目标的等型重数恰一。自身情形由 $\dim\bigwedge^2 L=1$ 且其余分量最高权较小；异参数情形另有两角之间的张量，但它在四个因子上只各有最高权一。故 $b_*a^*$ 从所述副本给出到 $H^2(\widetilde D)$ 的单射，复合目标投影后仍为同构。

[普通上同调消失](./05-support.md)说明其像与 $\nu^*H^2(D)$ 交为零。由此得到所称的全纯二式下界和非有理奇点。这里甚至能在阿贝尔来源与目标之间选定一枚不可约三维对应，先映到除子解消。因为 $B$ 简单且 $a$ 不是常值，它的像平移后生成 $B$，所以 $W'$ 的不规则数至少为 $\dim B$。这个不规则数下界没有加在 $\widetilde D$ 上。
