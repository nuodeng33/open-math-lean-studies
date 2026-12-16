# L20 总引：下界平衡权三射线的排除范围

取 $4<q\le6,\ p=2q/(q+1)$，即 $8/5<p\le12/7$。假设固定任意两个有限输出维数、任意有限列数与相容宽度的**严格下界全局极小** $T$ 存在，所有块可实或复；用 [L05](L05-three-ray-lower-bound.md) 记号
$$
 C=C_p(T),\ S=CC^\top,\ H=S^{1/(q+1)},\quad
 W=(TT^*/\gamma)^{1/(q+1)},\quad
 \gamma=\|TT^*\|_{q/(q+1)}/\|S\|_{q/(q+1)}<1 .
$$
$H\succ0,\ H_{12}>0$。设 $\rho$ 为 $H$ 的小大谱比，$t=\rho^{q/4}\in(0,1),\ r=t^2$；$w\in(0,1/2]$ 为两行在标量最大谱点的较小权。

**结论。** 若 $\{c_jc_j^\top\}$ 张成实对称二阶阵空间（$c_j$ 为 $C$ 的列），必有
$$
                       w<\frac r{1+r}.
$$
不要求梯度逐项非负。若消列至外积独立，故只余小权三列或两列；不能据此把任意给定平衡权输入的局部极值当成全局最坏点。$q=4$ 已由 [L19 总引](L19-final-lower-three-halves-to-eight-fifths.md) 独立覆盖**全部**输入。本文未将结论延过 $q=6$。

证明如下。反设 $w\ge r/(1+r)$。用 [L20](L20-integer-degree-positive-mixing.md) 和 [L20a](L20a-half-power-row-shifts.md) §1 的真实行伸缩及质量配平，按 [L18 §3](L18-paired-lower.md) 证明
$\mathcal W_{q/2}(W)\ge\mathcal W_{q/2}(H)$。具体域如下，闭接缝可选择任一整组，不把相邻两组的移位或切点拆配：

* $2/5\le t<1$：L20a 图 2，双移位 $49/100$。
* $17/100\le t\le2/5$：[L20b](L20b-middle-pole-tangent.md) 表 M0–M5。$w\ge.20$ 用 M4/M5；其余按 $t=.20,.28$ 分段，首段 $w>.02$，其后二段 $w>.03$。
* $7/320\le t\le17/100$：[L20c](L20c-complementary-paired-window.md) 表 C0–C3，按 $w=.20$ 分割。
* $0<t\le7/320$：置 $n=2-2/q,\ J=[w+(1-w)t^{2n}]^{1/n}$。若 $J\ge t$，用 [L20d](L20d-geometric-tangent.md)；若 $J\le t$，用 [L20e](L20e-balanced-common-cut.md)，长行两个变分在同一切口 $11L/20$ 消去差商。$J=t$ 即 $w=t^n/(1+t^n)$，两者皆可。

再按 L20a §3 仅用 U64 的**纯代数**引理将半幂比较送到 $q/3$ 次（权等号时亦可）。而在三独立外积下，L05 (7)–(8) 给 $\mathcal C(W)>\mathcal C(H)$ 与 $\mathcal D_q(W)\le\mathcal D_q(H)$，由 [L19](L19-two-channel-support.md) 取 $a=q/3$ 的双正系数支撑严格迫使 $\mathcal W_{q/3}(W)<\mathcal W_{q/3}(H)$，矛盾。$q=6$ 对应 $u=q-2a=2=q-4$，仍属该引理，未用邻域外推。本链为经典推导加整数及带误差外包的数值证书，不是 Lean 验证。各稿以自己的重放命令为准；C++ 共享 [check_r12.cpp](check_r12.cpp) 及 [R12 误差契约](R12-long-row-compact.md)、[π 澄清](R12-erratum.md)。
