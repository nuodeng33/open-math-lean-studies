# 球面上的霍奇类（六）只需在一枚球面上产生一个非零整数

**工作手证，待复核。** 结合 [I](./sphere-I.zh.md) 至 [V](./sphere-V.zh.md)。测试球面的实维固定为 $2p$，将容许的光滑射影环境的复维 $d$ 提高到 $d>2p$。这样可以直接用插值对应的转置，**保持任意代数类上的零配对**。只需找一个非零读数，不必预先指定它的整数值，也不要求在整个骨架上作出目标类。

取 $p\ge2$，$N=2p$。称 $\varphi:\mathbb S^N\to Y$ 为霍奇球面，若
$$
        \beta=\mathrm{PD}_Y\,\varphi_*[\mathbb S^N]
               \in H^{2d-N}(Y,\mathbb Q)
$$
非零且具有 $(d-p,d-p)$ 型。下面只考虑单连通光滑连通复射影 $Y^d$，且只考虑光滑嵌入，要求 $\varphi^*T Y$ 作为复丛平凡。

**工作定理。** 一般有理霍奇猜想等价于下述非零性要求。

> 在每张上述 $Y$ 的每一枚上述球面上，有一份整代数循环 $Z\in\mathrm{CH}^p(Y)$，使
> $$
>                        \int_{\mathbb S^N}\varphi^*\mathrm{cl}(Z)\ne0.    \tag{1}
> $$
> 下一页将把 $d$ 降回 $2p$，保留 (1) 这一单个非零读数的要求。

## 一　将配对问题推到大环境

若一般猜想成立，$H^N(Y,\mathbb Q)$ 中有一枚 $(p,p)$ 类与 $\beta$ 配对非零。可用 Poincaré 对偶及纯可极化霍奇结构的半单性。也可用极化类 $h$ 取硬 Lefschetz 逆，写 $\beta=h^{d-2p}b$。因球面消去所有低正次乘积，$\beta h=0$，故 $b$ 本原，Hodge–Riemann 给 $\int_Y b\beta\ne0$。对该有理霍奇类用猜想并清分母便得 (1)。

反向若一般猜想不成立，由 II 第二节的维数及余维归纳，必有一张光滑射影 $X^{2p}$，中次有理霍奇类中代数类张成真子空间。中次有理霍奇类上的交型非退化。确实，按硬 Lefschetz 分解为正交的各本原部分，每档有理霍奇类上的型均定号。因此存在
$$
   0\ne\alpha\in\mathrm{Hdg}^p(X),\qquad
   \int_X\alpha\,z=0\quad(z\in\mathcal A^p_\mathbb Q(X)).             \tag{2}
$$

这里实际上 $p\ge2$，因为余维一已知。条件 (2) 不要求预先找出哪枚正交投影由代数对应给定。

由 [sum-zero-II](./sum-zero-II.zh.md)，有单连通光滑射影簇 $V$ 与保次数的实际有理代数对应 $J:X\rightsquigarrow V$、$L:V\rightsquigarrow X$ 满足 $LJ=1$ 于 $H^N(X)$。只求本页结论时，用该文式 (3) 及有限平展盖的推拉就够了，因为 $N>2$，曲线项在这个次数已为零。也可用主册 W1441 的同维版本。

按 I、III 构造 $\operatorname{Sym}^p(V\times V\times\mathbf P^1)$ 的单连通光滑射影解消，末尾再乘 $\mathbf P^1$，所得记作 $Y$，$d=\dim Y>2p$。置 $\delta:V\to V\times V,\ x\mapsto(x,x_*)$，以 $\sigma$ 表示两个因子的互换。记 $D$ 为 I 第二节给出的插值拉回，从 $Y$ 先限最后一个 $\mathbf P^1$ 的固定点。考虑**两份实际保次数有理代数对应**
$$
   C=B\big(\operatorname{pr}_1^*-\operatorname{pr}_2^*\big)J,\qquad
   A=L\,\delta^*\,\frac{1-\sigma^*}{2}\,D ,
$$
其中 $B$ 包含前后的射影直线拉回。由 I (2) 及 III 第一节，
$$
         AC=1\text{ 于 }H^N(X),\qquad
         A\,D^N(Y)=0,\qquad A\,c_p(TY)=0 .                          \tag{3}
$$
反对称后沿 $\delta$ 拉回，第二槽的常值映射给零，这里只使用 $N>0$。

## 二　同一个转置保住正交性

令
$$
                  \beta={}^{t}\!A\,\alpha\in H^{2d-N}(Y,\mathbb Q).
$$
由于 $A$ 在 $H^N$ 上满，$\beta\ne0$，且型为 $(d-p,d-p)$。由 (3) 它消去 $D^N(Y)$ 和 $c_p(TY)$。更重要的是，对任意 $z\in\mathcal A^p_{\mathbb Q}(Y)$，
$$
                          \int_Y\beta\,z=\int_X\alpha\,(Az)=0 ,     \tag{4}
$$
因为 $A$ 是保次数的实际代数对应。这里特意在大维的 $Y$ 上取转置，避免把到乘积正交补的抽象投影当作代数运算。

II 的 Hurewicz 计算在任意维数的单连通光滑射影簇上都给出，$D^N(Y)$ 的同调零化子恰为有理球面像。故 $\mathrm{PD}_Y^{-1}\beta$ 的某个正整数倍来自一枚光滑球面。因 $2N<2d$，一般位置后可取嵌入。其环境复切丛的限制由 (3) 与 III 末节的 Bott 计算为平凡。由 (4)，这枚非零霍奇球面不满足 (1)，矛盾。

## 三　全空间的一组幂等关系

按 (3)，$A^t$ 有实际左逆 $C^t$ 于 $H^N(X)$。因此 $E=A^t C^t$ 在 $H^{2d-N}(Y)$ 上是幂等，像包含于消去 $D^N(Y)+\mathbb Q c_p(TY)$ 的子空间。这一次幂等的箭头本身是实际代数对应。

用 [sum-zero-II](./sum-zero-II.zh.md) 的 Chow 投影版本时，可把 $AC$ 也严格写成投影。事实上 $D B$ 沿有序互异开部按平展商计算，每一 $g_s$ 拉回是一份 $s$ 倍对角加 $p-s$ 倍常值的和。这是 Chow 对应的等式，因与各给定互异标记形成的图相交时，逆向图在这整个位置都是平展的，每个排列按重数一给一份图。先作两槽之差并将两个固定点选成相同，常值项为零。沿 $\delta$ 的读出为 $1$ 减去同一个常值。

令 $P_X$ 为 sum-zero-II 中的投影，先有 $LJ=P_X$。设 $v_*$ 是 $\delta$ 固定的点，$\pi_0^V$ 是其常值对应。把 $L$ 改为 $P_XL$。则 $P_X L\pi_0^V=0$，因为 $L$ 作用在常数动机后只来自 $\mathrm{CH}^0(X)$，被 $P_X$ 消去。故上述常值项完全消失，得 $AC=P_X$ 于有理 Chow 对应层。取 $J=JP_X$ 以后，$E$ 也在该层幂等。
