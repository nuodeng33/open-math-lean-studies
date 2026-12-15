# R04：低指数三射线极值的非退化内点，保留全部梯度符号

**命题。** 取 $3/2<p<2$，在两个任意固定的有限输出空间上，允许任意有限列数和相容列宽，取 [L05](L05-three-ray-lower-bound.md) 的未正则化下界全局最坏点。沿用该文记号
$$
 s=p/2,\quad t=p/(2-p),\quad l=t-1,\quad \kappa=t+1,\quad
 C=C_p(T),\quad S=CC^t,\quad\operatorname{tr}S^s=1,\quad Q=TT^*,
$$
$$
 \gamma=\|Q\|_s,\quad W=(Q/\gamma)^{1/\kappa},\quad H=S^{1/\kappa},
 \qquad V=H^{-1}C,\qquad R=VV^t=H^l .
$$
对每个 $\delta>0$，存在只依赖 $\delta$ 的 $\epsilon>0$，使得在 $3/2<p<3/2+\epsilon$ 上，**严格**最坏点 $\gamma<1$ 若有三个线性无关的标量列外积 $c_jc_j^t$，就不可能同时有
$$
              \lambda_{\min}(R)\ge\delta,\qquad R_{12}\ge\delta. \tag{1}
$$
不要求 $V$ 非负、$Q$ 非奇异、某个槽或某一列质量离开零。条件 (1) 也可等价地按固定紧区间的意义改为 $\lambda_{\min}(S),S_{12}$ 同时一致离零：在 $p$ 接近 $3/2$ 时 $R=S^{l/\kappa}$ 与 $S=R^{\kappa/l}$ 是紧参数下的连续幂变换，标量二阶阵的非对角元在正谱紧区间上由严格正的差商相连。

这里仅排除满足 (1) 的三射线**极值**，没有证明所有满足 (1) 的实际输入下界，也不把带符号的 $V$ 当成普通非负上界表。经典推导，未 Lean。

## 1. 正正列提供无维锚

记 $a=t/l$，故 $1/a+1/t=1$，$2a=p/(p-1)$。在接近端点时可取 $5/2\le 2a<3$。令 $X=W^l$，则
$$
 \operatorname{tr} X^a=\operatorname{tr} R^a=1,\qquad
 W=X^{a-1},\quad H=R^{a-1}.
$$
行投影 $P$ 在对应空间上取第一行。由 L05 (7)、(8) 及其一阶行质量，
$$
 \operatorname{tr}P W^t=\operatorname{tr}P H^t,\qquad
 \Delta=\mathcal C(W)-\mathcal C(H)>0,\qquad \mathcal D_t(W)\le\mathcal D_t(H), \tag{2}
$$
其中 $\mathcal C(B)=\operatorname{tr}PB(I-P)B^l$，曲率 $\mathcal D_t$ 跟 [R03](R03-contact-modular-bridge.md) 一致。只有最后一条曲率才用到三条独立射线。

在 L05 (4)–(5) 写 $J=\gamma V,\ Y_{ij}=J_{ij}U_{ij}$。有 $\|U_{ij}\|_{2a}\le1$，原块非零时取等。L05 的 $Y$ 与下文 R03 的模谱平方根不是同一变量。因 $YY^*=\gamma X$，按各列再按两行取 Schatten $a$ 三角不等式，得
$$
 1=\|X\|_a\le \gamma\sum_{ij}V_{ij}^2
     =\gamma\operatorname{tr} R\le 2\gamma.
$$
令 $\mathcal P=\{j:V_{1j},V_{2j}>0\}$。非零列的两个分量不能都非正，因为 $H V_j=c_j$ 非负、非零，且 $H$ 逐项严格正。故
$$
 \sum_{j\in\mathcal P} V_{1j}V_{2j}\ \ge R_{12}.
$$
对 $j\in\mathcal P$ 写 $r_j=V_{2j}/V_{1j}$，$\eta_j=\delta_j J_{1j}J_{2j}\ge0$，L05 (5)、(7) 给
$$
 \gamma^{-1}H-M_j=\eta_j
    \begin{pmatrix} r_j&-1\\-1&1/r_j\end{pmatrix},\qquad
 \sum_{j\in\mathcal P} V_{1j}V_{2j}\eta_j
 \le \gamma^{-2}\sum_j\delta_j(J_{1j}J_{2j})^2=\Delta/\gamma .
$$
取 $0<d=\delta/4<1$（仅考虑 (1) 非空的情形）。斜率不在 $[d,d^{-1}]$ 的正正列总交叉质量至多 $d\operatorname{tr}R\le\delta/2$。于是存在 $j\in\mathcal P$ 且 $d\le r_j\le d^{-1}$，使 $\eta_j\le2\Delta/(\gamma\delta)$。**这里不要求该列的质量本身有统一下界。** 因 $HV_j$ 严格正，这一列两个原块都非零。

## 2. 代入模谱二阶桥

固定这列，令 $D_i=U_{ij}U_{ij}^*$，故 $\operatorname{tr}D_i^a=1$。两行补零到同维，$U_{1j}U_{2j}^*=D_1^{1/2}K D_2^{1/2}$，$K$ 可取收缩。用酉矩阵替代 $K$ 最大化与 $W_{12}$ 的交叉实迹（迹范数对偶），因 $R_{12}>0$，交叉贡献不会下降。作第二行内酉换基吸收该酉矩阵，仍写 $W,D_i$。置
$$
 D=D_1\oplus D_2,\qquad X_0=D^{1/2}(R\otimes I)D^{1/2}.
$$
得到
$$
 \operatorname{tr}W X_0\ \ge\ \operatorname{tr} M_j R
     \ \ge\ \gamma^{-1}-O_\delta(\Delta)\ \ge\ 1-O_\delta(\Delta).       \tag{3}
$$
这是新的辅助矩阵，不要求保留原列相位，也不要求它是一条原极值列。

现在以 $(a,t;X,R;W,H)$ 代入 R03 的 $(s,q;X,S;A,B)$。具体地，R03 (3) 的带余量 ALT 及 (4) 的双谱平方距离只要 $\operatorname{tr}D_i^a=1$、(1)、(3)，因此存在 $Z_0\succeq0,\ \operatorname{tr}Z_0^2=1$ 使
$$
       \|W^{t/2}-H^{t/2}\otimes Z_0\|_2^2\lesssim_\delta\Delta .
$$
再由 R03 (6) 的二阶 Hermite 拟合，$\operatorname{tr}W^t$、第一行质量及 $\mathcal C$ 的三个标量微分一致可逆，以 (2) 头两项控制一次项。R03 (7) 即给
$$
 \big|\mathcal D_t(W)-\mathcal D_t(H)-2\Delta\big|
            \lesssim_\delta(t-3)\Delta .
$$
这些步骤不要求 $X$ 是原来的正表上界极值，仅用列锚、归一化和上述行质量。由于 $t\downarrow3,\ \Delta>0$，与 (2) 末项矛盾。这就证明命题。

**剩余。** 这里尚未处理 $R$ 退化、$R_{12}\to0$、或只有两条射线且没有相应对偶曲率的情形。固定维度上能先取极值，不意味着对变化的维度取矩阵序列极限；全证没有使用后者。
