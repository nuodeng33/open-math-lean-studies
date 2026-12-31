# 小余维霍奇轨迹的线性次数范围

**待独立审查的工作证明。** [Otwinowska，Sur les variétés de Hodge des hypersurfaces，定理 1、§0.3.4](https://arxiv.org/pdf/math/0401092#page=2) 给出了下面结论的 $d\ge Cb^a$ 版，明确讨论了改成关于 $b$ 的线性界。下文保留原文的留数理想与截断 Hilbert 函数引理。改变的是要平移的方程族。选低次消去式生成的理想 $J$，只沿 $F+(J^2)_d$ 变形。这保持了基点处的一阶信息，整族奇点只会出现在基点之外。利用这个族，证明不需要约化理想的生成次数界，也不需要先证每个基分量都位于给定超曲面。

## 1　精确目标

固定光滑连通复射影簇 $Y$，$\dim Y=N+1$，很丰沛线丛 $\mathcal O_Y(1)$，$1\le n\le N/2$。用 $S=\bigoplus_{k\ge0} H^0(Y,\mathcal O_Y(k))$，$K_j=H^0(Y,K_Y(j))$。令 $X=X_F\subset Y$ 光滑，$F\in S_d$，取
$$
   0\ne\lambda\in F^nH^N(X,\mathbb C)_{\rm ev},\qquad
   H^N(X)_{\rm ev}=\ker(i_*:H^N(X)\to H^{N+2}(Y)).
$$
在全方程参数空间中考虑 $\lambda$ 平坦移动后仍落在 $F^n$ 的局部解析集。取通过 $F$ 的一个**约化不可约分支**，其实际余维至多 $b d^n/n!$，其中 $b\ge1$ 为整数。

本稿的结论是，对任意 $\varepsilon>0$，存在只依赖 $Y,\mathcal O_Y(1),\varepsilon$ 的 $C$，使得
$$
 d\ge C b\quad\Longrightarrow\quad
 N=2n,\qquad
 \lambda\in\operatorname{span}_{\mathbb C}\{[Z_i]_{\rm ev}\},
 \quad \sum_i \deg Z_i\le (1+\varepsilon)b .                      \tag{1}
$$
$Z_i\subset X$ 为不可约 $n$ 维子簇。$\lambda$ 有理时系数可选有理。对射影空间环境，本原修正本身代数，所以得到原类的代数性。一般环境的结论是**消失投影的张成**，不预设逆 Lefschetz 对应已代数。即使还不知道环境修正代数，对于非零消失有理 $(n,n)$ 类，也有一份真实 $Z_i$ 与其配对非零，可用过该 $Z_i$ 的除子检出原类。

特别在射影空间中，这覆盖实际余维至多 $c\,d^{n+1}$ 的整个范围，$c>0$ 只需足够小。它没有覆盖一般霍奇类，尤其不能把切空间很大直接当成实际余维很小。

## 2　从原文取用的输入

在所选分支的很一般光滑点工作，仍记作 $F,\lambda$。令 $\Theta\subset S_d$ 是该约化分支的切空间，余维至多 $b d^n/n!$。对 $r\ge0$ 定义齐次理想
$$
 (E_r)_k=\left\{P\in S_k:
     \int_\lambda\operatorname{Res}
     \frac{P\omega}{F^{n+r+1}}=0
       \text{ 对全部 }\omega\in K_{(n+r+1)d-k}\right\},\qquad E_{-1}=S .
$$
以下清单标明原文依赖，均取自 [同一预印本](https://arxiv.org/pdf/math/0401092)。希腊字母与原文局部记号不必相同。

* §1 与命题 1。$E_r=(E_{r+1}:F)$，$\Theta\subset(E_0)_d$，且
$$
               E_{r-1}^2\Theta\subset E_r\qquad (r\ge1).          \tag{2}
$$
使用约化分支的真实切向。其根据是在分支上局部延续一个消去元，乘另一个消去元后微分。在很一般点可以对可数多项秩条件同时工作。还存在与 $d$ 无关的 $s_0\ge0$，使梯度理想 $\mathcal J_F$ 在次数 $d+s_0$ 无基点，$\mathcal J_F\subset E_0$。若 $P$ 和沿锥上齐次向量场的所有导数均在 $E_{r-1}$，则
$$
                         \mathcal J_F P\subset E_r .               \tag{3}
$$
这是命题 1(1),(3) 的直接合用，另见原文引理 7。
* §1.2.5 的低次版。取固定足够大的 $m_0$，使 $K_{m_0}S_j=K_{m_0+j}$ 对全部 $j\ge0$ 成立，记 $u=\dim K_{m_0}$，$D_r=(n+r+1)d-m_0$。用 $K_{m_0}$ 的一组基，得到 $u$ 个定义在 $S_{D_r}$ 的顶次泛函。其消去理想之交记 $\widehat E_r$。$E_r\subset\widehat E_r$，且在 $k\le D_r$ 时相等。对齐次 $P$，非单位 $(\widehat E_r:P)$ 是至多 $u$ 个 Gorenstein 理想的交，socle 次数为 $D_r-\deg P$。单位分量略去，可重复非单位分量补足数目。下面只在低次使用两理想相等。
* §5.1.3。$N+2$ 个无公共基点的齐次式生成的理想在所有次数 $\ge\sum\deg+C_0$ 与 $S$ 相等，$C_0$ 只依赖固定环境。也可由无基点 Koszul 复形及 Serre 消失直接得到。
* [引理 2、3，§5.2](https://arxiv.org/pdf/math/0401092#page=12)。给定小常数 $\eta>0$，只要 $d\ge C_\eta b$，若 $I$ 是上述至多 $u$ 个 Gorenstein 理想的交，socle 次数至少 $(n+1)d-m_0$，$\dim S_d/I_d\le b d^n/n!$，则 $I$ 里有 $N-n+1$ 份次数 $\le\eta d$ 的式子，公共零集维数至多 $n$。这条使用原文引理 2，低次估计不要求 $I$ 的基点条件。若 $I_{d+s_0}$ 无基点，则由引理 3 存在纯 $n$ 维子概形 $V$，$\deg V\le(1+\varepsilon)b$，$I_V\subset I$，且 $I_V$ 与 $I$ 到 $d-c_1\deg V-c_2$ 次均相同，其中 $c_1,c_2$ 固定。**没有使用引理 5。**

这里无须预设 $E_0$ 真。若 $E_0=S$，下节的低次平方步骤也适用于 $r=1$，然后逐次给出 $E_r=S$，矛盾于 $\lambda\ne0$ 和高极点留数张成。以下先证明该步骤。

## 3　一份低次理想的全部幂

取 $\eta<1/(4(N+3))$，$\gamma=\lfloor\eta d\rfloor$，放大 $C$ 使 $\gamma\ge(1+\varepsilon)b$，$\gamma\le d-c_1(1+\varepsilon)b-c_2$，$d-2\gamma\ge3$。必要时缩小原来的 $\varepsilon$。记 $k=N-n+1$。对所有 $r\ge1$ 同时有
$$
  2r\gamma\le rd,\qquad D_r-2r\gamma>
               (n+1)(d+s_0)+ k r\gamma+C_0 .                     \tag{4}
$$
这只用 $(k+2)\eta<1$ 及 $d$ 超过一个固定常数。

先证明若 $P,Q\in E_{r-1}$ 齐次，次数各 $\le r\gamma$，则 $PQ\in E_r$。反设不然，则 $I=(\widehat E_r:PQ)$ 为真。由 (2)，$\Theta\subset I_d$，且由 (4) 其 socle 参数至少 $(n+1)d-m_0$。由引理 2，$I$ 中有 $k$ 份次数 $\le\gamma$ 的方程，公共零点维数至多 $n$。$PQ$ 和全部一阶导数均在 $E_{r-1}$，由 (3) 可再选 $n+1$ 份次数 $d+s_0$ 的梯度理想方程，合在一起无公共零点。§5.1.3 给出的消失次数严格小于 $I$ 任一非单位 Gorenstein 分量的 socle 次数，矛盾。这正是原文引理 8 的低次平方论证，此处 $\gamma$ 是 $d$ 的固定小比例。

令 $J$ 为 $(E_0)_\gamma$ 在 $S$ 中生成的理想。上段已经排除了 $E_0=S$。对 $\widehat E_0$ 用引理 3，$J$ 的集合基点 $W$ 正好是 $V_{\rm red}$。这里仅需次数 $\deg V$ 的集合方程。具体地，在一个给定的外点，对各不可约分量 $V_i$ 选一份不经过该点的投影锥方程，次数 $\deg V_i$。取其在相应泛点概形长度 $b_i$ 次幂，再对全部分量相乘。由于 $V$ 纯且无嵌入分量，泛点上极大理想的 $b_i$ 次幂为零，乘积属于 $I_V$。若需要排除“纯”的歧义，原文引理 3(2) 将 $I_V$ 表示成完全交理想对一个元素的冒号，商为完全交商的子模，故无嵌入分量。乘积次数 $\sum b_i\deg V_i=\deg V$，可补到 $\gamma$ 而保留外点非零。另一方面 $(E_0)_\gamma=(\widehat E_0)_\gamma=(I_V)_\gamma$。

现在证明
$$
                           J^{r+1}\subset E_r\qquad (r\ge0).        \tag{5}
$$
$r=0$ 由定义。设 $r\ge1$ 且 $J^r\subset E_{r-1}$，取 $J^{r+1}$ 的任一生成元乘积 $P$，次数 $(r+1)\gamma$。$P$ 及全部一阶导数都在 $J^r$，故 $\mathcal J_F\subset(E_r:P)$。上段的低次平方已给 $J^{2r}\subset E_r$，因而
$$
                       J^{r-1}\subset(E_r:P).
$$
若 $r=1$ 已完成。否则取 $J_\gamma$ 中一般 $k$ 份式子，公共零点维数至多 $n$，这由 $\dim W=n$ 逐次切割得到。取各自的 $r-1$ 次幂，补 $n+1$ 份 $d+s_0$ 次梯度理想方程，全部落在 $(\widehat E_r:P)$ 并且无公共零点。其总次数不超过 (4) 的右侧减 $C_0$，而 $\deg P\le2r\gamma$。同一 socle 矛盾推出 $P\in E_r$，归纳完成。

## 4　仿射族的奇点和固定部分

取向量空间 $A=(J^2)_d$，参数族
$$
            \mathcal X=\{(y,H)\in Y\times A:\ (F+H)(y)=0\}.
$$
每一份 $H$ 都在 $W$ 上消失至二阶，故在 $W$ 上纤维截面保持 $F$ 的一阶喷射。所有纤维沿 $W$ 光滑，且在那里公共部分为 $B=X\cap W$。$F$ 不必消于整个 $W$。在 $Y\setminus W$ 上能任意指定函数值，所以 $\mathcal X$ 是光滑拟射影簇，对 $A$ 射影。它在 $Y\setminus W$ 上是一份仿射空间丛。

记 $\Delta$ 为有奇点的参数集。任给 $Y\setminus W$ 中一或两点，可选 $p\in J_\gamma$ 在这些点均不为零。$A$ 含 $p^2 S_{d-2\gamma}$，故可独立指定一点的二阶喷射，或两点的一阶喷射。后一项只需在一点乘以经过另一点并在那里二重消失的平方线性式，再乘一次式调节一阶喷射。因而带标记奇点的关联集是 $Y\setminus W$ 上的仿射丛，维数 $\dim A-1$。两个不同奇点的关联集维数至多 $\dim A-2$，标记 Hessian 退化也降至少一维。带标记奇点的投影是闭的，因其可在整个 $Y\times A$ 内定义且上方没有 $W$ 中的奇点。故 $\Delta$ 是不可约超曲面，一般点是唯一普通双点，常数项能变动所以给横截光滑化。特别不需要 $W$ 自身光滑。

在 $U=A\setminus\Delta$ 上看中次上同调的单值作用，基点为 $0$。其固定部分恰为
$$
   i^*H^N(Y,\mathbb Q)
    +\operatorname{span}_{\mathbb Q}\{[B_j]: B_j\subset B,\
                      \dim B_j=n,\ N=2n\}.                         \tag{6}
$$
的确，由 [Deligne 全局不变圈定理](https://www.numdam.org/article/PMIHES_1971__40__5_0.pdf#page=37)，固定类来自 $\mathcal X$ 的光滑射影紧化。可保留整个已经光滑的 $\mathcal X$ 再紧化。限制到 $Y\setminus W$ 上的仿射丛，此类来自 $H^N(Y\setminus W)$。因为 $2\operatorname{codim}_Y W\ge 2(N+1-n)\ge N+2$，带支撑对偶给 $H^N(Y)\simeq H^N(Y\setminus W)$。因此减去一个环境类后，在 $X$ 上只剩支撑于 $B$ 的类。带支撑对偶将它们写成 $H_N(B)$ 的像，$\dim B\le n$，故只能是 (6) 的各分量。反向，环境类与固定子簇各自给单值不变类。

## 5　让全部幂变成同一份代数支撑

对每个 $H\in A$，有 $H^{r+1}\in J^{2r+2}\subset E_r$。任取 $\omega\in K_{nd}$，考察
$$
      t\longmapsto\int_{\lambda_t}\operatorname{Res}
                        \frac{\omega}{(F+tH)^n}.
$$
常数项由 $\lambda\in F^n$ 为零。其 $r+1$ 次微分是使用 $H^{r+1}\omega$ 的第 $n+r+1$ 阶极点积分的倍数，故亦为零。所有方向同时如此，函数在 $U$ 的万有覆盖上恒零。由高次数时的 Griffiths 留数描述，或原文 §1.1，回到基点后的全部单值轨道落在 $F^n$。

若 $\lambda$ 不固定，则有某条绕一般节点参数的小圈移动它。确实 $A$ 是仿射空间，补集的基本群由这些小圈及其共轭生成，且判别式不可约使所有一般小圈共轭。Picard–Lefschetz 公式表明 $(T-1)$ 的像至多一维，故该小圈的整条像线包含于轨道的复张成。由共轭，所有小圈像线的和 $D$ 都在 $F^n$。单值保持非退化中间交型，故 $D^\perp$ 是这些小圈的公共固定部分，即 (6)。

但 $H^{0,N}(X)_{\rm ev}$ 非零。伴随公式与 Serre 消失给 $h^{N,0}(X)$ 随 $d$ 无界，环境维数固定。这个非零空间同 (6) 正交，必在 $D$ 中，和 $D\subset F^n$ 矛盾。于是 $\lambda$ 固定。取 (6) 的消失投影，由 $\lambda\ne0$ 得 $N=2n$。各 $B_j$ 是 $W$ 中整个 $n$ 维分量，其互异者次数和不超过 $\deg V\le(1+\varepsilon)b$。

## 6　把支撑带回原来指定的点

上述证明可在所选约化分支的很一般点使用。取足够小的单连通参数邻域，在该分支选一列这样的点趋近原点。每个点的有序不可约分量数有界，取子列使个数和各次数固定。由相对 Chow 空间的适当性再取子列，使各分量趋于原纤维中的有效循环。光滑射影族内，基本循环类随相对 Chow 空间局部常值，因而在平坦局部系统标架下这些类在子列尾部等于极限类。这里也可改用有界次数约化子簇的有界性、射影 Hilbert 空间和普遍平坦族来做同一专门化。消失投影由固定环境和除子类决定，与平移相容。因此极限循环的消失投影仍张成给定 $\lambda$，总次数不增。拆成不可约分量，得到 (1)。

## 7　核查边界

本稿使用 Otwinowska 引理 3 的线性范围和原文留数公式，无须其引理 5 的正则度界、命题 4 的预先包含证明或完整线性系上的单值不可约定理。仿射族与 [Otwinowska–Saito 对带固定子簇的全体截面的研究](https://arxiv.org/abs/math/0404469) 有关，这里单独证明所用子族的固定部分及节点性质。若只要消失代数类的张成，可以只用引理 2 得到 $\dim W\le n$，由 (6) 直接读出支撑，代价是放弃 $(1+\varepsilon)b$ 的小次数上界。此时专门化仍有 Bézout 给出的固定次数上界。完整结论仍待独立查错，未据检索宣布优先权，更没有得到不限余维的一般有理霍奇猜想。
