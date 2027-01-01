# 尖点整核（六）先作最长次差分再问形式盘上能否实现

**工作手证，待复核。** 沿 [V](./cusp-V.zh.md) 的任意复簇 $X$、代数数模型 $Y$、$i:X\hookrightarrow Y_\mathbb C$、底维 $s$、$H$ 与 $h=c_1(H)$，$h^s=e[X]$。使用主册 W1409–1410。在 $Y/k$ 上取形式盘的相容群 $\mathcal L$ 与实际环给出的像 $\mathcal D$。令 $N=\mathcal T_H-1$，同一记号用于整 $K_1$ 上的扭线丛差分。置
$$
                W(Y)=\bigoplus_{j=0}^{n+s} H^j(Y,\Omega^j_{Y/k}),
    \qquad \overline A(Y)=\operatorname{span}_k\Gamma_k(Y).
$$
写 $I^j\subset H^j(X,\mathbb Q)$ 为所取族的单值不变部分，$I^{p,p}=I_\mathbb C^{2p}\cap H^{p,p}(X)$，$W_I=\bigoplus_p I^{p,p}$。本页把普通对角型用 de Rham 比较和逐次 Tate 归一化识别。$A(X)$ 始终指实际代数循环的有理 Betti 像。

## 一　一个逐系数的比较

W1410 及负循环陈特征的乘法给
$$
        \mathcal L=t W(Y)[[t]],\qquad
        \mathcal D=t\overline A(Y)[[t]],\qquad
        N b=(\exp(h)-1)b.
$$
第三式逐层可验。扭线丛后对普通一次 $dt$ 的读数只乘该线丛的陈特征，因为它来自 $Y$，不提供 $dt$。作零常数项积分后作用相同。$N^s$ 于是等于乘 $h^s$，$N^{s+1}=0$。

按 $t$ 阶逐系数扩到 $\mathbb C$（即各有限截断扩标量再取极限，记作 $\widehat\otimes$），有
$$
 \boxed{\quad
       \left(\frac{N^s\mathcal L}{N^s\mathcal D}\right)
                  \widehat\otimes_k\mathbb C
              \simeq t\big(W_I/A(X)_\mathbb C\big)[[t]].\quad}      \tag{1}
$$
将一枚 $h^s z$ 送到 $i^*z$ 即给逐系数映射。它在分子上可逆，由 V 式 (3) 及不变圈像的霍奇严格性即得。分母的对应正是 V 式 (2)。特别地，一阶系数在 $Y$ 上的第 $p+s$ 格维数恰为
$$
                 \dim_\mathbb C I^{p,p}-a_p(X).
$$

## 二　它在原簇的相容群与实际群之间占哪一段

对 $X$ 记 $W_X=\bigoplus_pH^p(X,\Omega^p_{X/\mathbb C})$，$W_{\rm abs}=\operatorname{im}(HH_0(X/k)\to W_X)$。有
$$
                 A(X)_\mathbb C\subseteq W_I
                      \subseteq W_{\rm abs}\subseteq W_X .
$$
中间包含因为 $Y$ 上的比基形式来自 $k$，经 $i$ 拉到 $X$ 可先保留绝对微分，再作普通投影。这里 $i$ 是从复纤维到 $Y_\mathbb C$ 的态射，复合到 $Y$ 总是 $k$ 态射，所获绝对像又对复标量封闭。

于是 W1410 在 $X$ 上的**普通**相容像模实际像有短正合列
$$
    0\longrightarrow
    \left(\frac{N^s\mathcal L}{N^s\mathcal D}\right)
                       \widehat\otimes_k\mathbb C
    \longrightarrow t\big(W_{\rm abs}/A(X)_\mathbb C\big)[[t]]
    \longrightarrow t(W_{\rm abs}/W_I)[[t]]
    \longrightarrow0 .                                               \tag{2}
$$

第一项对应从固定代数数总空间下来的方向。另一端之外还可能有无法通过第一列算术微分检验的 $W_X/W_{\rm abs}$。这三个层次在单个有理霍奇输入上的意义如下。

* 属于 $W_{\rm abs}$ 由 W1380 的一阶核检验。
* 属于 $W_I$ 恰好是在主册 W1381 中取得代数数模型上的有理霍奇原像。确实 W1381 已给出取自这份 $Y$ 的方向，反向只要它来自 $Y$ 的纯型复向量，由不变圈及可极化有理霍奇结构的半单性，若其本身贝蒂有理，即可选有理霍奇原像。
* 通过前两项后，它在 (1) 的一次系数中为零，恰好表示它已经是有理代数类。这里使用代数类有理子空间扩标量的忠实性。

即使一个方向在形式盘上有相容解，后两项仍须证明。特别 (1) 的分母是先要求原像实际，再乘同一 $h^s$。不能只要求乘完后所得相容系数是实际的。下一页计算这一区别的有理霍奇部分。
