# 一个实调节子测量与完整参数曲线上的消去

沿主册 1815–1817，取 $X$ 光滑连通复射影，$\dim X=n$，$1\le p\le n$，$q=n-p+1$。取光滑闭 $(p,p)$ 形式 $\alpha$ 代表实类，假定
$$
                  \int_W\alpha=0\quad(\dim W=p,\ W\subset X\text{ 代数}).
                                                               \tag{1}
$$
本页前半不要求其有理。对 $\xi\in\mathrm{CH}^q(X,1)$ 取有理函数循环表达
$$
    \xi=\sum_i(W_i,f_i),\qquad \dim W_i=p,\qquad
                     \sum_i\operatorname{div}_{W_i}f_i=0
                     \quad\text{于 }Z_{p-1}(X).
$$
用整数重数，省略写出。实调节子在 $\alpha$ 上的值按固定非零归一化记为
$$
           R_\alpha(\xi)=\sum_i\int_{W_i}\log|f_i|\,\alpha .           \tag{2}
$$
公式与高阶 Chow 符号见 [Chen–Lewis，Real Regulators for Products of Elliptic Curves，开头两页](https://www.ms.u-tokyo.ac.jp/journal/30-3-3.pdf#page=2)。亦可在每个函数图的解消上积分。按 Poincaré–Lelong 和紧 Kähler 上 $\partial\bar\partial$ 引理，闭链条件使它不依赖 $\alpha$ 的光滑代表。分解类由 (1) 消去。本组仅讨论这种实数值。

## 一　完整曲线

令 $C$ 为光滑连通射影曲线，给代数循环 $\Gamma$ 在 $C\times X\times\mathbf P^1$ 上，纯维 $p+1$，各项支配 $C$，且无一项落在 $w=0,\infty$。$w$ 是末因子的坐标。假定在非空开部 $C^o$ 上，每一纤维各项都不含于 $w=0,\infty$，并且推至 $X$ 的零极差为零。于是
$$
          U(t)=\int_{\Gamma_t}\log|w|\ \operatorname{pr}_X^*\alpha
                                                                      \tag{3}
$$
在 $C^o$ 上为常数。实际函数图族是特例；若投到 $X$ 时有有限度数，可用函数域范数，维数不足 $p$ 的项直接为零。

在整个 $C$ 上先取分布
$$
         U=(\operatorname{pr}_C)_*
          \big(\log|w|\,[\Gamma]\wedge\operatorname{pr}_X^*\alpha\big).
$$
局部可积性可逐项拉至解消，亚纯函数的对数模局部可积。其 $dd^c$ 是零极差推前后与 $\alpha$ 的积分。零极差在 $C\times X$ 上只剩竖直项。确实每个支配 $C$ 的不同不可约项在几何一般纤维上不会共同具有顶维分量，故纤维的整循环等式已消去它们。竖直项在有限个参数上只给 $p$ 维的代数循环，故全部由 (1) 消去。因此 $dd^cU=0$。由分布的调和正则性及 $C$ 紧连通，$U$ 为常数。

在一般参数上由纤维积分给出 (3) 几乎处处等于这个常数。[下一页](./656-regulator-continuity.zh.md) 说明在整个好开部上逐点成立，且不要求每个函数的极零都横截。
