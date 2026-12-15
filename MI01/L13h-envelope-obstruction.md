# L13h：谐压缩包络并非全轴凸，二阶有理否证

**边界诊断，不是 MI-01 反例。** [L13g](L13g-transposed-saddle-harmonic.md) §1 的 $\phi_z$ 固定 $P,W$。设 $f(v)=\min_N\phi_{1/v}(N)$，$v>0$。即使优化了全部形状，$f$ 也不一定处处局部凸。因此不能通过声称全局凸性将 L13g (1) 的切线条件降成任意 $V_0>0$。这里的 $V_0=1/100$ 不在逆半区参数所需的内区间：该区 $Z=aG_K(a)(1+n)\le aG_t(a)+O(k^2)\le t+O(k^2)$，故 $V_0=1/Z\ge1/t-O(k^2)$。不据此外推实际尚余的切线范围。

取 $t=4,\ K=3,\ q=8/3$，在实两阶上令
$$
 V_0=1/100,\quad T=\operatorname{diag}(4,1),\quad
 P=\begin{pmatrix}159/40&1/4\\1/4&1/63\end{pmatrix},\quad
 H_0=((1+V_0)T-P)/V_0,\quad W=H_0 T^{3/2}.
$$
$\det P=1/1680,\ \det H_0=2669/126$，两者正定，$W$ 可逆。断言
$$
 V_0^3 f''(V_0)=
 -\frac{131365411023323192136149}{5725113816178893265920000}<0 .
 \tag{1}
$$
因此取充分小 $\epsilon>0$，令 $z_1=1/(V_0-\epsilon),z_2=1/(V_0+\epsilon)$，两质量各半，形状取各自极小点，便有 $\sum\pi_j\phi_{z_j}(N_j)<\min_N\phi_{1/V_0}(N)$，即使两侧的谐预算正好相等。

## 证明

令 $\mathcal A(S)=\operatorname{tr}S^4/4,\ B=WW^\top$。由 L13g §1 的配方，对 $v>0,\ H\succ0$ 都有
$$
 f(v)\ge g(v,H)=\frac{\mathcal A(P)-(1+v)\mathcal A((P+vH)/(1+v))}{v}
                    -\operatorname{tr}H^{-1}B .
$$
若 $g_H=0$，即 $((P+vH)/(1+v))^3=H^{-1}BH^{-1}$，取 $N=H^{-1}W$ 就有等号。$(V_0,H_0)$ 满足此式。$g_{HH}$ 在正定锥严格负定（第一项的 Hessian 严格为负，逆矩阵项非正），所以驻点由隐函数定理在邻域内光滑延拓，$f''=g_{vv}-g_{vH}g_{HH}^{-1}g_{Hv}$。这个配方亦允许复矩阵形状，所用驻点仍给等号。

为可复算，以下取 $v=V_0$，写
$$
 \Delta=T-P,\quad M=vH_0,\qquad
 \mathcal L(D)=\frac{T^2D+TDT+DT^2}{1+v},\qquad
 \mathcal R(D)=M^{-1}D T^3+T^3 D M^{-1}.
$$
在实对称空间内求唯一 $Y$ 满足 $(\mathcal L+\mathcal R)Y=\mathcal L\Delta$。对 $g$ 求导，$g_{HH}=-v(\mathcal L+\mathcal R)$，$g_{Hv}=-\mathcal L\Delta/v$。由 L13g (3) 前的微分恒等式，
$$
 v^3 f''(v)
   =2D_{\mathcal A}(P,T)-\operatorname{tr}(\Delta-Y)\mathcal L(\Delta).
$$
三元有理高斯消去即得 (1)；见同目录 `check_l13h.py`，仅用 Python 标准库。该例说明非交换谐权的伪强化确实会失败，不改变 L13g 已证的充分条件。
