# 581　将校正形式也放在同一小管内，秩不随精度增加

取第 579、580 页的 $D_\epsilon$、$\beta_\epsilon$。存在固定秩 $r$、固定列数 $t$，以及光滑投影 $\widetilde\Pi_\epsilon$ 到平凡 $\mathbf C^t$ 内的秩 $r$ 子丛，使其诱导酉联络 $\widetilde D_\epsilon$ 有
$$
           \operatorname{ch}(\widetilde D_\epsilon)
                               =r+a\beta_\epsilon                       \tag{1}
$$
逐点成立。投影仍然在 $S$ 的 $O(\epsilon)$ 管外恒定，且所有 $\ell$ 阶导数为 $O_\ell(\epsilon^{-\ell})$。$r,t$ 可只依赖 $n$，次数界的常数可依赖整链与 $X$。

## 一　局部恰当形式只用有界数目的小坐标

固定一阶 $j$。所需校正是 $dB_{p,\epsilon}$（$j=p$ 时）或 $-dB_{j,\epsilon}$（其余各阶）。将包括符号的原形式记为 $\gamma$。它支撑在 $S$ 的 $O(\epsilon)$ 管内，且
$$
                    |\nabla^\ell\gamma|
                          \le C_\ell\epsilon^{1-2j-\ell}.
$$
取间距 $\epsilon$ 的极大点集，用半径 $2\epsilon$ 的球作光滑分割单位，导数逐阶至多 $C_\ell\epsilon^{-\ell}$。例如用同一个径向截断于正常坐标上再除以总和。点集能分成仅依赖 $n$ 的有限个颜色，使同色的 $4\epsilon$ 球互不相遇。由紧流形足够小球的体积与欧氏球一致可比即可。忽略乘分割函数后恒零的各球。

用缩放坐标 $z_i=x_i/\epsilon$，每球内的一份原形式为若干项
$$
                    f_I\,dz_{i_1}\wedge\cdots\wedge dz_{i_{2j-1}}.
$$
因坐标换算给 $\epsilon^{2j-1}$，$f_I$ 及其关于缩放变量的所有逐阶导数都有统一界。将每个 $z_i$ 截断成 $3\epsilon$ 球内紧支、在 $2\epsilon$ 内不变的函数。同颜色同下标的 $f_I$ 和各枚对应 $z_i$ 分别加起来，再作同样的表达，因同色支撑不交，所得和不变。如此全局只需有界数目的项，每枚函数在管外为零，且 $\ell$ 阶导数有 $C_\ell\epsilon^{-\ell}$ 界。

## 二　每份平凡线的联络也由投影给出

按第 570 页第一节作 $\prod\tau_i=1$ 的符号和，每一条新增线上要给出的联络为
$$
                     d+\mathrm i\sum_{a=1}^j f_a\,dg_a
$$
其中常数已并入 $f_a$，所有函数都有刚才列出的支撑及导数界。取统一大常数 $M$ 使 $w_{a,\pm}=1/(4j)\pm f_a/(2M)$ 一致严格正。取到 $\mathbf C^{2j+1}$ 的单位列
$$
                  \left(1/\sqrt2,\
                    \left(\sqrt{w_{a,\pm}}\,e^{\pm\mathrm i M g_a}
                                          \right)_{a,\pm}\right).
$$
其诱导联络正是所需者，因为权的总和恒一，正负两项之差乘 $M$ 正为 $f_a$。列在管外是常量，所有导数有同样的界。将它们独立直和，并按需以常量投影补齐总秩。符号表的每条恰当校正贡献只在一阶，故得 (1)。此处不需要依靠任意联络的嵌入定理给出管外的行为。
