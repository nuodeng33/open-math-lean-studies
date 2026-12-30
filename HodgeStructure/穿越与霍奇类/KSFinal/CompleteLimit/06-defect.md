# 任意固定曲面与非常一般完全交曲面的整霍奇缺失量

令 $X$ 固定光滑连通复射影，$Y$ 为相对于 $X$ 非常一般、典范类非负的光滑完全交**曲面**。包括四次、$(2,3)$、$(2,2,2)$ 三类完全交 K3 以及其余所有 $\sum d_i\ge N+1$ 的完全交曲面。设

$$
       \mathcal Z^{2p}(X)=
           \operatorname{Hdg}^{2p}(X,\mathbb Z)/
              \operatorname{im}\big(CH^p(X)\longrightarrow H^{2p}(X,\mathbb Z)\big).
$$

则有非典范同构

$$
\begin{aligned}
 \mathcal Z^{2p}(X\times Y)\ \simeq\
      &\mathcal Z^{2p}(X)\ \oplus\ \mathcal Z^{2p-2}(X)\
                    \oplus\ \mathcal Z^{2p-4}(X)\\
      &\oplus\ \big(H^{2p-2}(X,\mathbb Z)_{\rm tors}\big)^{\oplus(b_2(Y)-1)} .
\end{aligned}
\tag{1}
$$

特别地，若 $X$ 也是曲面，全体 $\mathcal Z^{2j}(X)$ 由点及整 $(1,1)$ 定理消失。因此 $X\times Y$ 的缺失只在余维二出现，恰有 $b_2(Y)-1$ 份 $H^2(X,\mathbb Z)_{\rm tors}$。取 $X$ 为 Enriques 曲面，$Y$ 取上述任何一类非常一般完全交 K3，得到 $(\mathbb Z/2)^{21}$。这里是整系数结论，没有给出有理霍奇反例。

## 一　一个有限轨道不可能漏过原始方向

将 [整格证明](./03-lattice.md) 的交数配对乘上 Picard–Lefschetz 公式所需符号记为 $q$，定向使得
$$
 T v=v+q(v,\sigma)\sigma,\quad q(\tau,\sigma)=1,\quad q(\tau,\tau)=0.
$$
最后一项也对偶数 $m$ 成立，因为两份半径相邻的实环面不相交且同调。配对在单值下不变。

若整同调的一个整数值泛函 $\ell$ 在单值下有有限轨道 $\mathcal F$，记
$$
                   B(x,y)=\sum_{f\in\mathcal F}f(x)f(y).
$$
这是对称、半正定、单值不变的整配对。由 $B(T\tau,Tv)=B(\tau,v)$，令 $c=B(\tau+\sigma,\sigma)$，展开得
$$
           B(\sigma,v)=-c q(v,\sigma),\qquad
           B(g\sigma,v)=-c q(v,g\sigma).
$$
因 $\tau$ 是各 $g\sigma$ 的整数和，得到 $B(\tau,\tau)=0$，故所有 $f(\tau)$ 为零。取轨道即说明 $\ell$ 在整格 $P$ 上为零。这里不用单值群的分类，论证对第一份全部维数有效。

## 二　精确识别两边

任一有理霍奇类在非常一般参数处的轨道有限。可在每个固定总次数中先清分母，除去扭结。由 [Cattani–Deligne–Kaplan](https://arxiv.org/abs/alg-geom/9402009)，删去可数批非占优 Hodge 轨道像之后，全部平行移动仍为霍奇类，故轨道在整格中的有理张成上保持正定极化，因而有限。正定性是极化在固定 $(p,p)$ 型子空间上的正定性，极化可由族中相对充足类的原始分解给出，不要求逆算子是代数对应。对 $X$ 部分逐个取有理坐标，上一节说明 $Y$ 中间部分只有环境方向 $h$ 可能幸存。

另一方面，[环境读数](./05-ambient.md)在 $c=p,\ k=2p$ 给出真正的整代数类。$P^\vee$ 的全部读数为零，因为 $2p-m<2p$。其余恰为 $X$ 上的整代数类分别乘 $1,h,[\mathrm{pt}]$，由[顶支撑次数的识别](../IntegralLimit/05-cycles.md)可见。选取 $\mathbb Z h$ 的任一直和补，补中扭结全部为整霍奇类，却无一非零者是代数投影。由此得到 (1)。

对一般维完全交同样得到 $H^{2p-m}(X,\mathbb Z)_{\rm tors}$ 的 $\operatorname{rank}P$ 份直和作为 $\mathcal Z^{2p}(X\times Y)$ 的一个直和因子。这里不声称给出了其余高次环境方向上的整商群。
