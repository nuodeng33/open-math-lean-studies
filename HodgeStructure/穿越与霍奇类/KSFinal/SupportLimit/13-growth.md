# 加入一条非常一般的椭圆曲线，普通缺失比例不变，广义缺失有精确放大率

沿用[第四份](./04-deficit.md)，取对全部 $X^n$ 同时适用的非常一般 $E$。记 $h_n(X),a_n(X)$ 分别是 $X^n$ 的普通有理 Hodge 类总维数和代数类总维数，$\Delta$ 为广义过滤缺失总维数。则
$$
\begin{aligned}
 h_n(X\times E)&=\operatorname{Cat}_{n+1}h_n(X),\\
 a_n(X\times E)&=\operatorname{Cat}_{n+1}a_n(X),\\
 \Delta((X\times E)^n)&=4^n\Delta(X^n).
\end{aligned}
$$
第一式由联合 Hodge 群的直积性。$H^*(E)$ 的极大环面特征标为 $2+z+z^{-1}$，取 $n$ 次幂后，零权重数减二权重数即为平凡 $\mathrm{SL}_2$ 模的重数，等于
$\binom{2n}n-\binom{2n}{n+2}=\operatorname{Cat}_{n+1}$。第二式的向上界也用这份张量直积分解。$E^n$ 上普通 Hodge 类都是代数的，取其代数对偶基逐个缩并任何混合代数类，可知 $X^n$ 侧系数已经代数。反向用外积。最后一式是第四份的结论。

因此只要
$$
          \liminf_{n\to\infty}
        \frac{\Delta((X\times E)^n)}{n^{3/2}h_n(X\times E)}
                                <\frac{\sqrt\pi}{8},
$$
就已保证 $X$ 及 $X\times E$ 全部幂的广义有理霍奇猜想。因为 $4^n/(n^{3/2}\operatorname{Cat}_{n+1})\to\sqrt\pi/4$，然后使用[半数恢复的广义版](../HalfDensity/07-coniveau.md)。特别地，即便只知道混合幂上的广义缺失除以普通 Hodge 维数有界，也已足够。

若 $X$ 的所有幂已知普通有理霍奇结论，则左边存在扩充实数意义下的极限，恰为 $\sqrt\pi/4$ 乘该文中的离散重数和。非零时至少为 $\sqrt\pi/2$。上述条件只是缺失量的阈值，未证明一般 $X$ 的混合幂必定达到它。
