# 加法中卷积的双向算子步骤及包络代数张成的 Lean 范围

[ScaleWords](./ScaleWords) 对应 [269](./sum-pencil-press.md)–[270](./sum-pencil-return.md)，始于两张图上的线性代数。以下给出每一份假设的实际来源。系数特征零。

## 一　先由真实相遇读 $XY$

沿 269 记 $H,V,b,\tau$，代码把 $\tau$ 写作 $t$，$L\subset\operatorname{End}H$ 是对李括号封闭的线性空间。[enters](./ScaleWords/SwRead.lean) 是 $bL\tau$，[returns](./ScaleWords/SwRead.lean) 是 $\{P:\tau P b\in L\}$。$XY$ 指两张上的 $X,Y$ 延到 $V$ 相乘，在此前的几何中就是 $X\otimes Y$。

[Meeting](./ScaleWords/SwLocal.lean) 的 $M=JD$ 是相遇经线减恒等，把 $J$ 从 $\partial_a\partial_dV$ 线性延到全部 $V$。只在 $D$ 的像上读 $J$，给定的恰是
$$
                 bJ D=D,\qquad
      DJD=((1+u)(1+v)-1)D,\qquad
                     D\tau=-uv,
$$
$u=T_a-1,\ v=T_d-1$。令 $X=\log T_a,\ Y=\log T_d$，于是 $u-X,\ v-Y,\ \log(1+M)-M$ 分属 $X,Y,M$ 的次数自二起的多项式。这是 [Tail](./ScaleWords/SwTail.lean) 类型，允许任意有限尾项而非限定于指数与对数的系数。输入 $M$ 加该尾项在 $L$。已知幺幂元的对数在群李代数内是手证的代数群事实。

[Along](./ScaleWords/SwTransfer.lean) 指 $a\in\operatorname{End}V$ 有一枚 $A\in L$ 满足 $ab=bA,\ A\tau=\tau a$。269 第一节中中心化 $N$ 的子群在 $V$ 上的像包含两张原群直积的像。这里取复代数群的闭像及群同态的微分满到像的李代数。因此每个原李代数方向都有 Along。尤其用两张 Jacobson–Morozov 元之和的一半，可同时使 $[a,X]=X,\ [a,Y]=Y$，与正文分开取两次权等效。

[collides](./ScaleWords/SwTransfer.lean) 从上述输入推出 $XY\in bL\tau$。它先推出 $b\log(1+M)\tau$ 与 $-XY$ 之差只含总权至少三的向量，再沿 $\operatorname{ad}(a)$ 作实际的有限步投影，以此去掉任意高尾。不需要在 Lean 中输入 269 的分式级数恒等式。

## 二　从边张量到总偶次

[FromMarks](./ScaleWords/SwGenerated.lean) 是相遇输入所得的 $XY$ 的表，允许相加、数乘及对有 Along 的算子取伴随作用。[Deck](./ScaleWords/SwBridge.lean) 取两侧原李代数在 $V$ 上的像集 $S,T$，要求每个 $x\in S,y\in T$ 的 $xy$ 可按此表生成。这是 269 第二节末的简单理想分离。由第一节的微分满性，表的线性张成在原李代数下稳定，也就在连通原群下稳定，所以该段的共轭分离原样有效。各枚 $x,y$ 自身可以来自原李代数的任意位置。

另输入 $b\tau=0,\tau b\in L$、两侧彼此交换及各自平方的线性张成含恒等，后一项见 270 的迹型基。由此 [all_even](./ScaleWords/SwBridge.lean) 推出对 $i+j$ 偶，$\tau x^i y^j b\in L$。二重括号、交换位置的递推及两侧无剩余次数时的归纳均在包内。

## 三　包络代数中实际使用的 PBW 张成

[SwPBW](./ScaleWords/SwPBW.lean)–[SwBilinear](./ScaleWords/SwBilinear.lean) 在任意特征零域上的结合代数 $R$ 中工作。若 $I\subset R$ 是对交换子封闭的线性子空间，$I$ 中总长至多 $n$ 的词都在各枚 $y\in I$ 的 $0,\ldots,n$ 次单幂的张成 $P_n$ 内。这是实际证明的方向，不含标准 PBW 有序基的独立性断言。

具体取 $x,y\in I$，令
$$
                    s_n=\left.\frac d{dz}(y+zx)^n\right|_{z=0}.
$$
用差商的递推定义及次数下降插值在 Lean 中得到 $s_n\in P_n$。再证明
$$
                      (n+1)y^n x-s_{n+1}\in P_n .
$$
令左边为 $c_n$，则 $c_0=0$，$c_{n+1}=c_n y+(n+1)y^n(yx-xy)$。同时归纳 $P_n I\subseteq P_{n+1}$ 即得。特征零只用于所需的除法与分离插值点。

最后用 [Mirror](./ScaleWords/SwMirror.lean) 取 $R=U(\mathfrak g_1\oplus\mathfrak g_2)$，$I,J$ 两原李代数，$p$ 为作用，$q=p\circ\iota$ 是反序作用，生成元处 $q=-p$。[orbit](./ScaleWords/SwBilinear.lean) 是先一列 $I$ 词、再一列 $J$ 词所成乘积的张成；两者交换，故实际使用中充满 $R$。

* [read_words](./ScaleWords/SwAll.lean) 对任何该空间中的 $r$ 给 $\tau(p(r)+q(r))b\in L$。
* [symmetric](./ScaleWords/SwExact.lean) 给 $q(r)=p(r)$ 时直接插入 $p(r)$。自对偶时，每枚自伴随算子确有如此的 $r$，用 270 的满矩阵代数作用及取原像即可。
* [separate](./ScaleWords/SwExact.lean) 在任意矩阵可取 $p(r)$ 同时令 $q(r)=0$ 时，可插回任意矩阵。这份分离在非自对偶时由 270 的互素理想论证提供。

群的几何来源、简单理想分离、迹型非退化、取包络代数的具体表示、Burnside 定理与 271 全群识别仍是手证。
