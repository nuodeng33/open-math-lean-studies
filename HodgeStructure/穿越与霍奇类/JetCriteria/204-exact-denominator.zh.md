# 高宽度参数上的三种算术读数完全一致

固定[第 202 份](./202-dense-two-widths.zh.md)的整张参数开部，$e\ge4$，$R=3e-2$。在高宽度参数 $t$ 的曲线 $Y=Y_t$ 上，记 $d(t)$ 为换层等变非恒定态射 $Y\to E_3$ 的最小次数。椭圆曲线原点取固定的分支点，记 $\mathcal O=\mathbb Z[\zeta_3]$，$K=\mathbb Q(\zeta_3)$。设 $P$ 为 $H^1(Y,\mathbb Q)$ 上投到固定椭圆来源的正交投影，正交相对于杯积。则
$$
\begin{aligned}
 d(t)&=\min\{n>0:\ nP\text{ 保持 }H^1(Y,\mathbb Z)\}\\
     &=\sqrt{[\mathcal O^2:\operatorname{End}J(Y)]}.
\end{aligned}                                                       \tag{1}
$$
这里将两份有理端同态标量按大块、椭圆块的顺序排列。更精确地，
$$
        \operatorname{End}J(Y)
          =\{(a,b)\in\mathcal O^2:\ b-a\in d(t)\mathcal O\}.          \tag{2}
$$
故即使不指定哪一份椭圆映射，只看同一张曲线自身的整对应也能恢复这份费用。

## 1. 一条有理线的本原向量

令 $\Lambda=H^1(Y,\mathbb Z)$，用换层拉回将其视为 $\mathcal O$ 模。因底为射影直线，无不变一次，$\Lambda$ 无挠，且在这个 Euclid 环上自由，秩为 $R$。$H^1(E_3,\mathbb Z)$ 同样自由秩一，固定生成元 $u$。将 $\Lambda$ 通过 $\mathcal O\hookrightarrow\mathbb C$ 标记在 $V=H^1(Y,\mathbb C)_{\zeta_3}$ 内，即取指定角色投影。对任一非零 $v\in\Lambda$，令 $u\mapsto v$ 给出整线性箭头。它为 Hodge 态射恰当 $v$ 在 $A=V^{1,0}$ 内。

此时它就是一份换层等变态射 $f:Y\to E_3$ 的上同调拉回。确实，整一次 Hodge 态射的对偶在一次同调格上定义复环面同态 $J(Y)\to E_3$，复线性来自 Hodge 分次，射影性使之代数。再同以分歧点为原点的 Abel 映射复合。所有步骤与换层交换。反向每个态射也给这种箭头，平移不改变次数或拉回。

在高宽度参数处，$\Lambda\cap A$ 恰是一条 $K$ 线内的整点，作为饱和 $\mathcal O$ 子模自由秩一。本原生成元 $v$ 相差六个单位。其余 $\alpha v$ 所给的次数按 $|\alpha|^2$ 放大，因为椭圆曲线上乘 $\alpha$ 的同源次数是域范数。因此本原向量恰给最小次数 $d=d(t)$。

## 2. 投影与整阶

取一个最小映射 $f$。本原性使 $f^*$ 为整格直和嵌入。杯积配对幺模，所以伴随 $f_*$ 在整数上满射，且与换层交换。由 $f_*f^*=d$ 得
$$
                      P=d^{-1} f^* f_* .
$$
故 $P(\Lambda)=d^{-1} f^*H^1(E_3,\mathbb Z)$，最小正整数分母恰为 $d$。

在有理数上，端同态代数恰为 $K\oplus K$。因为复化后大块与其对偶在特殊线性群下不可约且互不同构，秩为 $3e-3>2$。另两条椭圆线有互异的圆权。故复交换代数维数为四。换层、$P$ 及恒等已给出这四维，并由一次 Hodge 理论实现为 Jacobian 的有理端同态。

整端同态的两个标量都是代数整数，故均在 $\mathcal O$ 内。反之 $a,b\in\mathcal O$ 给出 $aI+(b-a)P$，它保持整格恰当 $b-a\in d\mathcal O$，由上述投影像及饱和性即得。整一次 Hodge 态射又恰来自实际端同态，所以得到 (2)。其在最大整阶中的加法指数为 $|\mathcal O/d\mathcal O|=d^2$，证毕。
