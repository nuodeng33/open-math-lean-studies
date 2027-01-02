# 580　用有限传播把整链变成光滑形式，保持复型与管宽

沿[第 579 页](./579-carrier-local.zh.md)，固定 $X$ 上一份 Kähler 度量。写 $D_{\rm dR}=d+d^*$，$\Delta=D_{\rm dR}^2$，下文简记 $D=D_{\rm dR}$。取实偶 Schwartz 函数 $\chi$，$\chi(0)=1$，Fourier 变换光滑且支撑在 $[-1,1]$。记
$$
                    K_\epsilon=\chi(\epsilon D),\qquad
                          M_\epsilon=K_\epsilon^2 .
$$
两者由紧流形上自伴算子的谱演算定义。因为 $\chi$ 偶，它们都是 Hodge 拉普拉斯的函数，故保实结构、保次数、与外微分交换，且按 Kähler 恒等式保双次数。

**工作引理。** 有光滑闭形式
$$
               \beta_\epsilon=M_\epsilon[C]
$$
代表 $\alpha$，以及支撑在 $S$ 的 $O(\epsilon)$ 管内的光滑形式 $B_{p,\epsilon}$，满足
$$
 \begin{aligned}
     a\beta_\epsilon-\operatorname{ch}_p(D_\epsilon)&=d B_{p,\epsilon},\\
             |\nabla^\ell B_{p,\epsilon}|&\le C_\ell\epsilon^{1-2p-\ell},\\
     |\nabla^\ell\beta_\epsilon|&\le C_\ell\epsilon^{-2p-\ell}.
 \end{aligned}                                                         \tag{1}
$$
$\beta_\epsilon$ 也只在这一管内。若 $C$ 是有向复代数循环，允许带符号，则 $\beta_\epsilon$ 逐点为 $(p,p)$。

## 一　局部性及光滑核的定量界

$e^{itD}$ 的传播速度至多一。为核对此处支撑控制，取与距离函数成分的有界非负权
$\theta(\operatorname{dist}(x,K)-t)$，其中 $\theta$ 在负半轴为零且不减。在 $t\ge0$ 对初始支撑在 $K$ 的光滑解的带权平方范数求导。来自演化的项是与导数算子的交换子，绝对值至多 $\int\theta'|u|^2$，因为 $[D,f]=df\wedge-\iota_{\nabla f}$ 的算子范数至多 $|df|$。这恰被时间导数项消去。距离函数 Lipschitz 即足够，按一次弱导数分部积分。反时间同理，故支撑结论由 Fourier 表示给出：$K_\epsilon,M_\epsilon$ 的传播半径分别至多 $\epsilon,2\epsilon$。

对 $K_\epsilon$ 的固定点 $\ell$ 阶评价，有
$$
              |(\nabla^\ell K_\epsilon u)(x)|
                          \le C_\ell\epsilon^{-d/2-\ell}\|u\|_{L^2},
                                  \qquad d=2n .
$$
确实缩放半径 $\epsilon$ 的球至单位球，$D$ 是一阶椭圆算子，缩放后的系数及椭圆常数一致有界。迭代内估计及 Sobolev 嵌入，用有限批
$\epsilon^j\|D^j K_\epsilon u\|_{L^2}$ 控制缩放后的 $C^\ell$ 值，这些量由谱估计一致小于 $C\|u\|_{L^2}$，余下即体积及导数缩放。核左右各用一份评价并以 Cauchy–Schwarz 合成，得 $M_\epsilon$ 光滑积分核关于首变量的 $\ell$ 阶导数至多 $C_\ell\epsilon^{-d-\ell}$。

第 579 页的局部质量界给
$|\nabla^\ell M_\epsilon R_\epsilon|\le C_\ell\epsilon^{1-2p-\ell}$。对 $[C]$ 的局部质量用 $C\epsilon^{d-2p}$ 即得 $\beta_\epsilon$ 的界。后者的质量估计和第 579 页第一节一样，由实坐标投影及一般纤维点数界给出。$M_\epsilon$ 在谐和形式上恒等，故 $\beta_\epsilon$ 代表 $\alpha$。

## 二　再平滑一次的代价

置
$$
       P_\epsilon=\epsilon\,f(\epsilon D),\qquad
                  f(z)=\frac{\chi(z)^2-1}{z}.
$$
零点作光滑补值。这一算子 $L^2$ 范数至多 $C\epsilon$，传播半径仍至多 $2\epsilon$。后者由 $\chi^2$ 的 Fourier 表示及
$(e^{itz}-1)/z=\mathrm i\int_0^t e^{isz}ds$。对闭形式 $B$，
$$
                      (M_\epsilon-1)B=dP_\epsilon B .
$$
因为 $P_\epsilon B=\epsilon^2 D g(\epsilon D) B$，$g(z)=(\chi(z)^2-1)/z^2$ 偶且在零点光滑，$g(\epsilon D)$ 保闭，所以实为 $d^*$ 作用，次数低一，另一个 $d^*$ 消失。

取 $B=\operatorname{ch}_p(D_\epsilon)$，由第 561 页导数界，$|\nabla^\ell B|\le C_\ell\epsilon^{-2p-\ell}$。在任一半径 $\epsilon$ 球中，为求 $P_\epsilon B$ 可先将 $B$ 截止到半径 $4\epsilon$ 的同心球，保持这些界。将 $D^j$ 与 $P_\epsilon$ 交换，再用 $L^2$ 界，即得在内球上
$$
                  \epsilon^j\|D^j P_\epsilon B\|_2
                         \le C_j\epsilon^{1-2p+d/2}.
$$
缩放的同一椭圆估计给点值及各阶导数的所需界。最后取
$$
                B_{p,\epsilon}=P_\epsilon B-M_\epsilon R_\epsilon .
$$
由第 579 页 (1) 即得本页 (1)，连同支撑条件一起成立。此处从原始的带符号整链得到逐点纯型时，使用的是原链作为流已纯型，仅知其上同调类保型还不能在此步使用。
