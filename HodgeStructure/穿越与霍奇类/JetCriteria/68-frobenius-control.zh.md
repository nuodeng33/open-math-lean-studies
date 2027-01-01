# 固定仿射开片上逆弗罗贝尼乌斯每轮把次数缩小一个剩余域大小

本组面向原簇的泛点限制。先在混合特征下作有理微分形式的整模型计算。所用仿射开片固定，精度可以趋于无穷。以下为工作手证。

记 $\ell$ 为素数，$Q=\ell^b$，$R=W(\mathbf F_Q)$，$E=R[1/\ell]$。采用次数归一化 $v_\ell(\ell)=1$。取
$$
  B=R[x_1^{\pm1},\ldots,x_n^{\pm1},1/D],\qquad
  A=B[y]/P(y)
$$
其中 $D\bmod\ell$ 非零，$P$ 首一，$A/B$ 有限 étale。任一光滑几何整簇的非空仿射开部在特征零都可再缩小成这种单生成模型，并将有限数据铺开到好素地。微分一律对 $R$ 作，采用基 $d\log x_I$。设 $A^\dagger$ 为弱完成，$H^j=H^j_{\mathrm{MW}}(\operatorname{Spec}(A/\ell)/E)$。使用 [Monsky–Washnitzer 理论的有限性和好紧化比较](https://kskedlaya.org/weil-cohom/chapter-13.html#theorem-13.1.13)，以及[弗罗贝尼乌斯提升与迹](https://kskedlaya.org/weil-cohom/chapter-14.html)。下面给出具体的次数控制，不引用任何极点约化的定量界。

## 1　次数的两种记法

多项式次数指用 $x_i,x_i^{-1},1/D,y$ 表示时最小的总次数。系数取 $R$，形式取各系数次数的最大值。另一种记法是取含 $0$ 为内点、包含 $D$ 所有指数的充分大整立方体 $\mathcal P$。用
$$
  B_t=D^{-t}\!\!\sum_{u\in t\mathcal P\cap\mathbb Z^n}\!\! R x^u,\qquad
  A_t=\sum_{i<\deg P} B_t y^i
$$
计费，$t\in\mathbb Z_{\ge0}$。有 $B_sB_t\subset B_{s+t}$，$B_t\subset B_{t+1}$。两种费用加一后相差有界因子。由 $P$ 首一，消去每个过高的 $y$ 次幂所增加的底次数至多是固定常数。$d$ 作用在一次生成元上仅带来固定次数，由 $P'(y)$ 可逆可见。

一个重要的整性细节是
$$
                  A_t\cap\ell^m A^\dagger=\ell^m A_t .              \tag{1}
$$
模 $\ell$ 后 $D$ 非零，故每个 Laurent 分子均逐项被 $\ell$ 整除。按 $y$ 的基展开即可，迭代得任意 $m$。这里用了 $A^\dagger/\ell=A/\ell$。

把各系数属于下列集合的整 $j$ 形式记为 $\mathcal B_s^j$，$s\ge1$，
$$
       \mathcal B_s=\left\{\sum_{h\ge0}\ell^h f_h:
                               f_h\in A_{\lfloor s(h+1)\rfloor}\right\}.
$$
它们在普通 $\ell$ 进完成中均为紧加法子群，因为是紧格直积的连续像。并集为整弱完成。这里 $A^\dagger=\bigoplus_{i<\deg P}B^\dagger y^i$ 由同一首一消去和次数线性控制可见。将 $\mathcal B_s$ 中 $A_t$ 换成第一种多项式次数也得到相同并集及线性可比的费用。

## 2　一个基变换

取固定 $R$ 的 $Q$ 次弗罗贝尼乌斯提升 $\phi$，在底上 $\phi(x_i)=x_i^Q$。$D(x^Q)$ 模 $\ell$ 是 $D^Q$，在弱完成中可逆。$P^\phi(y)$ 模 $\ell$ 以 $y^Q$ 为单根，故由弱完成的 Hensel 性有 $\phi(y)$。相对弗罗贝尼乌斯在 étale 映射上是同构，所以
$$
                 1,\phi(y),\ldots,\phi(y)^{\deg P-1}
$$
仍为 $B^\dagger$ 上的基。基变换及逆均有整弱完成的矩阵元。在第 $j$ 次形式上 $F_j=Q^{-j}\phi^*$ 保持整性，作用只是将各系数施以 $\phi$。

接下来在该新基上对各底系数取算子 $\psi_B$。它把 $\phi(B^\dagger)$ 上分解中其余指数类丢掉，只取 $x^0$ 的系数并执行 $\phi^{-1}$。以下公式也直接证明分解与次数估计。

## 3　底上的压缩公式

写 $D^Q=D(x^Q)-\ell G(x)$，$G$ 的支撑在 $Q\mathcal P$。给 $f=H/D^t\in B_t$，$k=\lceil t/Q\rceil$，则
$$
 f=\sum_{h\ge0}\ell^h c_{k,h}
             \frac{H D^{Qk-t}G^h}{D(x^Q)^{k+h}},
\qquad (1-z)^{-k}=\sum_{h\ge0} c_{k,h}z^h .
$$
各项 Laurent 分子支撑在 $Q(k+h)\mathcal P$。按 $\mathbb Z^n/Q\mathbb Z^n$ 的指数类拆开，每项都是 $x^\rho\phi(B^\dagger)$ 的和，$0\le\rho_i<Q$。分子除去 $x^\rho$ 再将指数除以 $Q$，所得次数不超过 $k+h+C$。这种分解唯一。先模 $\ell$ 检验，在有理函数域中各剩余类线性独立，接着逐次提升。

特别对 $\rho=0$，没有额外误差，得到
$$
                   \psi_B(B_t)\subset
                        \sum_{h\ge0}\ell^h B_{\lceil t/Q\rceil+h}.    \tag{2}
$$
合并上面的 $y$ 基变换，定义 $V_j$ 将各系数唯一写成 $\sum_\rho x^\rho\phi(g_\rho)$ 后输出 $g_0$，仍乘同一 $d\log x_I$。由固定逆矩阵的弱完成界及 (2)，存在固定 $C$ 满足
$$
                     V_j(\mathcal B_s^j)\subset\mathcal B_{s/Q+C}^j.
                                                                    \tag{3}
$$
确实，当初始第 $u$ 层、逆矩阵第 $v$ 层、分母展开第 $w$ 层合并，总指标为 $h=u+v+w$，输出次数至多 $(s(u+1)+C_0(v+1))/Q+1+w$。

在任一次有 $V_j F_j=1$，且 $V_{j+1}d=Q\,d V_j$。第二式由 $x^\rho$ 的微分不改变剩余类直接可见。故两者均作用于上同调，并由有限维性互逆。写 $\Phi$ 为真正的 $Q$ 次弗罗贝尼乌斯作用，得到
$$
                 V_j=Q^j\Phi^{-1}\qquad\text{在 }H^j\text{ 上}.     \tag{4}
$$

## 4　固定费用的闭形式的类一致有界

对每个固定 $s$，存在 $e(s)$，使所有 $\mathcal B_s^j$ 中闭形式的类都在 $\ell^{-e(s)}\Lambda$ 内，$\Lambda$ 为 $H^j$ 的任一固定整格。说明一个不需要预设上同调商拓扑的证明。

取整格基的弱完成闭代表 $\theta_i$，允许固定分母。$\mathcal B_s^j\cap\ker d$ 在普通完成中紧且闭。每个元素属于某份
$$
           \ell^{-a}\Big(\sum R\theta_i+d\mathcal B_t^{j-1}\Big),
                          \qquad a,t\in\mathbb Z_{\ge1}.
$$
这些集合也都是紧子群。它们与上面紧群的交构成可数闭覆盖。由 Baire 定理，其中某个交有内点，因而是开子群。紧性使其指数有限，补上有限个陪集的固定代表即可。次数零的情形取边界为零。

迭代 (3) 得到
$$
     V_j^k(\mathcal B_s^j)\subset
             \mathcal B_{s/Q^k+C/(1-Q^{-1})}^j .                    \tag{5}
$$
故当 $s\le Q^k$，对这些闭形式的类施以 $(Q^j\Phi^{-1})^k$ 后有与 $s,k$ 均无关的统一整分母。这一步的常数允许依赖固定模型和剩余特征。
