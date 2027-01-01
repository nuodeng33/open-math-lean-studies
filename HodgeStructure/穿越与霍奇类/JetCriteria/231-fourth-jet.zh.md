# 任意阶有理霍奇张量的保持条件，可由一枚四位置投影逐阶完整读回

给定同一底上的有限列可极化有理纯 Hodge 变分 $V_w$，各项权 $w$ 可不同，同一权可先直和。令 $V=\bigoplus_w V_w$。取任意中心，在平坦标架里给出任意一批贝蒂有理霍奇张量 $v_\alpha$，可在 $V_w$ 的任意有限张量、对偶和 Tate 扭转中取，次数不限。各自先按权做适当 Tate 扭转，令它们在中心为 $(0,0)$。以下始终使用平坦延拓。

**工作定理。** 存在一个有理张量 $P$，在中心为 $(0,0)$，满足
$$
     P\in\operatorname{Sym}^2\mathfrak g,\qquad
     \mathfrak g=\bigoplus_w\operatorname{Lie}\operatorname{Aut}(V_w,Q_w)
                      \ \subseteq\ \bigoplus_w\operatorname{End}(V_w).
$$
这里 $Q_w$ 为变分的固定极化。对每个过中心的局部复 Artin 环参数，
$$
            \big(\forall\alpha,\ v_\alpha\in F^0\big)
                        \quad\Longleftrightarrow\quad P\in F^0.       \tag{1}
$$
而且两种要求的局部解析理想完全相同。因而可以读出所有方向、所有接触阶数和同时交会的非约化信息。

若 $V=H^\bullet(X)$ 来自相对维数 $n$ 的光滑射影族，$P$ 直接放在
$$
                          H^{4n}(X^4,\mathbb Q)(2n)
$$
内。因为每个 $V_w^\vee$ 经 Poincaré 配对就是 $H^{2n-w}(X)(n)$。这个放置只用上同调，不要求预先知道任何 Künneth 投影是代数循环。结论有关保持型别的条件，不能由它推出原张量可用低阶张量经收缩生成。

## 1. 有理投影的构造

在中心取
$$
           L=\{A\in\mathfrak g:\ d\rho_\alpha(A)v_\alpha=0
                                        \text{ 对每个 }\alpha\}.
$$
$\rho_\alpha$ 为相应的张量作用。$L$ 是有理 Lie 子代数。即使给出无限批，也只需有限个线性条件，所有系数环上共同的核都是 $L$ 的扩标量。

在 $\mathfrak g$ 中用 $B(A,B')=\operatorname{tr}(AB')$。该形式在 $\mathfrak g$ 和 $L$ 上均非退化。取中心的 Hodge 度量，任一 $A\in\mathfrak g_\mathbb C$ 的 Hermitian 伴随是 $-\bar A$ 经过 Weil 算子的共轭，因为 $A$ 对极化无穷小反对称。复共轭保持 $L_\mathbb C$，且 Hodge 圆固定各 $v_\alpha$，故其伴随作用保持 $L_\mathbb C$，Weil 算子也如此。因此 $A\in L_\mathbb C$ 非零时，它的伴随 $A^\dagger$ 仍在其中，且 $\operatorname{tr}(A A^\dagger)>0$。$\mathfrak g$ 的情形相同。

取沿迹型正交补投到 $L$ 的投影 $P$。它有理，在中心与 Hodge 圆作用交换，且由自伴性可视为 $\operatorname{Sym}^2\mathfrak g$ 中张量，迹型为平坦的 Hodge 配对。$P$ 是否保持 $F^0$，等价于它作为 $\operatorname{End}\mathfrak g$ 的张量是否保持 $F^0$。几何情形的四位置嵌入也同样严格，因为它是直和分量间保型的分裂嵌入，在各纤维严格，局部按滤过适配标架即有同样的幂零底性质。

## 2. 固定一侧的反滤过

只固定中心反滤过 $\overline F_0$，不对变化中的参数取共轭。将变化的全纯 $F$ 与它作对置分解。对每份 $V_w$，
$$
            V_w=\bigoplus_{a} E^{a,w-a},\qquad
            E^{a,w-a}=F^a\cap\overline F_0^{\,w-a}.
$$
中心点横截，故这些分解在解析局部环、任意商环及所有局部 Artin 环中均成立。可直接用中心处行列式非零的两滤过互补同构检查。令 $D$ 在 $E^{a,w-a}$ 上作用为 $2a-w$。在中心记为 $D_0$。

由极化的双侧正交，$E^{a,w-a},E^{b,w-b}$ 只有 $a+b=w$ 时才可能配对非零。故 $D\in\mathfrak g_\mathbb C$，系数在当前参数环内。而 $D-D_0$ 相对于中心分次**严格降低**第一个 Hodge 指数。因为在固定反滤过的每一分次商，$D$ 和 $D_0$ 都按该商固定的同一标量作用。这个陈述不需要沿某条曲线取到一般位置。

对所有张量、对偶和扭转，诱导的分次算子都是 $d\rho(D)$，因为张量权相加，Tate 项的权差为零。每个给定的平坦 $v_\alpha$ 都已在固定的 $\overline F_0^0$ 中，故落在变化的 $F^0$ 恰当它在共同分解中只有 $(0,0)$ 项，即 $d\rho_\alpha(D)v_\alpha=0$。这对含幂零的环也成立，因为非零整数特征值为单位。同理
$$
          \forall\alpha,\ v_\alpha\in F^0\ \Longleftrightarrow\ D\in L,
           \qquad
          P\in F^0\ \Longleftrightarrow\ [\operatorname{ad}D,P]=0 .
                                                                    \tag{2}
$$
公式中均按当前环扩标量。

## 3. 正规化子里不能残留严格降次方向

若 $D\in L$，其伴随作用既保持 $L$ 也保持迹正交补，故同 $P$ 交换。反过来，若与 $P$ 交换，则 $\operatorname{ad}D$ 保持 $L$，特别
$$
                             [D,D_0]\in L,
$$
因为 $D_0\in L$。而 $\operatorname{ad}D_0$ 在严格降次部分只有有限个非零整数特征值。可在其上用一份有理多项式把每个特征值送到倒数。$L$ 对该多项式稳定，故由 $\operatorname{ad}D_0(D-D_0)\in L$ 得 $D-D_0\in L$。于是 $D\in L$。结合 (2) 得 (1)。

以上证明也可在每一组滤过方程的解析局部理想所定义的商环中互相应用。两组理想因此双向包含，证明的是局部理想本身相同。此处必须保留中心的一侧反滤过及 $D_0\in L$。单凭两个群的正规化子相同未必有这样的结论。
