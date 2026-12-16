# R15：任意标量谱比下，短行上的半幂转互补双幂

**范围。** 本文给出一个显式的双幂传递判据，假设半幂比较及短行压缩同向成立，在上下两侧分别应用。参数随真实标量谱比而变，不把下界的半幂比较从平衡权外推到失衡权，不把三射线排除当成任意输入的原命题。经典证明，无数值证书、未 Lean。

## 1. 参数与结论

设 $q>2,\ K=q-1,\ d=q/2,\ 1<a<d,\ b=q-a,\ \sigma=d-a>0$，故 $d<b<K$。二阶标量正定阵 $H$ 非对角，按比例归一至谱为 $1,r$，其中 $0<r<1$。取短行的投影 $P$，即其在最大谱点的权为较小者 $w$，$0<w\le1/2$；等长任选。记
$$
 D_j=w+(1-w)r^j,\qquad
 c=\frac{w}{(1-w)r^d},\qquad
 m=\frac{D_b}{r^\sigma D_a}=\frac{c+r^\sigma}{1+cr^\sigma}.
$$
$A$ 是任意配有对应两行正交分解的有限半正定矩阵，允许零谱；对应行投影也记作 $P$。写
$$
 \mathcal W_j(B)=\operatorname{tr}P B^j(I-P)B^{q-j},\qquad
 \Delta_j=\mathcal W_j(A)-\mathcal W_j(H),\qquad
 \epsilon_K=D_K^{q/K}-\operatorname{tr}(P A^K P)^{q/K}.
$$
所需的短行比较方向是 $\epsilon_K\ge0$，即 $\|P A^K P\|_{q/K}\le D_K$。仅假设短行配平 $\operatorname{tr}P A^q=D_q$，定义
$$
 \begin{aligned}
 N &=d(a-1)(1+r^{K+\sigma})-b(d-1)(r^\sigma+r^K)+K\sigma(r^{d-1}+r^b),\\
 D &=a(d-1)(1+r^{K+\sigma})-d(b-1)(r^\sigma+r^K)+K\sigma(r^{b-1}+r^d),\\
 \Gamma &=N/D,\qquad \gamma_0=\frac{d(a-1)}{a(d-1)} .
 \end{aligned}
$$
则 $N,D>0$ 且 $0<\Gamma<\gamma_0<1$。若
$$
                        \Gamma\le m\le1,                            \tag{1}
$$
有只依赖标量参数的 $\lambda>0,\ \eta\ge0$ 使
$$
                       \Delta_a\ \ge\ \lambda\Delta_d+\eta\epsilon_K. \tag{2}
$$
当 $m<1$ 时 $\eta>0$，包括下端 $m=\Gamma$。因此在 $\Delta_d,\epsilon_K\ge0$ 时，$\Delta_a\ge0$；只要两个前提中任一个严格，就有 $\Delta_a>0$，包括 $c=1$。注意 $m\le1$ 恰等价于 $c\le1$。判据 (1) 在这个半区内等价于
$$
                   c\ge\frac{\Gamma-r^\sigma}{1-\Gamma r^\sigma}.    \tag{3}
$$
更简便但较弱的充分下界为 $c\ge\gamma_0$。

## 2. 两个五项双切式

记 $v_j=(1,j,r^j,jr^j)^\top$。任意四个递增指数的列均有正行列式。先把指数同减最小者；在行上是两个二阶三角变换，行列式正。对 $0<l<k<L$ 展开
$$
 \mathscr D(0,l,k,L)=\det(v_0,v_l,v_k,v_L)
 =l(L-k)(r^l+r^{k+L})-k(L-l)(r^k+r^{l+L})+L(k-l)(r^L+r^{l+k}).
$$
$r\downarrow0$ 时首项给正号，整个 $(0,1)$ 上不可能为零：否则非零的四幂组合在 $1,r$ 各有至少二重零，违背实指数和的零数上界（置 $x=e^z$ 后连续用 Rolle；可参见 [L17 §1](L17-skew-support.md)）。特别地
$$
 N=r^{-d}\mathscr D(0,d,b,K),\qquad D=r^{-a}\mathscr D(0,a,d,K).
$$
五列 $v_0,v_a,v_d,v_b,v_K$ 的带交错号四阶余子式给系数号 $+,-,+,-,+$；把 $x^b$ 系数归一至 $-1$，即有
$$
                  E_1-r^\sigma\Gamma x^a+u_1x^d-x^b+v_1'x^K .
$$
其中 $E_1,u_1,v_1'>0$，有两个双零 $1,r$。同样把末指数改为 $q$，得
$$
                  E_2-r^\sigma x^a+u_2x^d-x^b+y_2x^q .
$$
第二个式的系数比由倒置对称得：若该式记 $F$，则 $x^q F(r/x)/r^d$ 也满足两个双零，且 $x^d$ 系数不变，由一维核必与原式相同。两式除 $1,r$ 以外在 $[0,\infty)$ 严格正，因为常数项正，按重数至多四个正零点。

比较两个比值所需的简单界是
$$
 \frac{N-\gamma_0 D}{K\sigma}
     =r^{d-1}+r^b-\gamma_0(r^{b-1}+r^d)-(1-\gamma_0)(r^\sigma+r^K).
$$
三对指数和均为 $K+\sigma$。除以 $2r^{(K+\sigma)/2}$，令 $v=-(\log r)/2>0$；所得严格负，因为
$$
 (\sigma+1)^2=\gamma_0(\sigma-1)^2+(1-\gamma_0)(K-\sigma)^2,
$$
且 $x\mapsto\cosh(v\sqrt x)$ 在 $x\ge0$ 上严格凸（直接按幂级数），两端平方不等。这里 $1-\gamma_0=\sigma/[a(d-1)]$。对固定 $q,a$，当 $r\downarrow0$ 时 $\Gamma\to\gamma_0$。

在 (1) 下把两式按 $(1-m)/(1-\Gamma)$ 和 $(m-\Gamma)/(1-\Gamma)$ 做凸组合并乘 $D_a$，得到
$$
 \Pi(x)=E+u x^d+v' x^K+y x^q-D_b x^a-D_a x^b\ge0,
$$
仅两节点取等，$u>0,\ v',y\ge0$，且 $m<1$ 时 $v'>0$。

## 3. 转回矩阵及严格号

对有限支撑概率分布 $\nu$ 写 $m_j=\int x^j\,d\nu$，令
$$
 \mathcal E(\nu)=\lambda m_d^2+\eta m_K^{q/K}+y m_q-m_a m_b,\qquad
 \lambda=\frac{u}{2D_d},\qquad \eta=\frac{K v'}{qD_K^{q/K-1}} .
$$
在 $\nu_*=w\delta_1+(1-w)\delta_r$ 上变分加常数为 $\Pi$；沿谱点同比伸缩求导，$q\mathcal E(\nu_*)=\int x\Pi'(x)\,d\nu_*=0$。固定 $m_a=D_a$，$\mathcal E$ 关于概率权凸，故
$\mathcal E(\nu)\ge\int\Pi\,d\nu\ge0$。取等则支撑于两节点，结合 $m_a=D_a$ 即为 $\nu_*$。按 $q$ 次齐次性恢复一般分布（全零单独取等），取等当且仅当是 $\nu_*$ 的某个伸缩。

在短行取 $P A^a P$ 的正交单位谱基，逐向量取 $A$ 的谱分布 $\nu_i$。由该基的选择、短行配平及对角 Jensen，
$$
 \begin{aligned}
 \sum_i m_a m_b&=\operatorname{tr}P A^a P A^b=D_aD_b-\Delta_a,\\
 \sum_i m_d^2&\le\operatorname{tr}(P A^d P)^2=D_d^2-\Delta_d,\\
 \sum_i m_K^{q/K}&\le\operatorname{tr}(P A^K P)^{q/K}=D_K^{q/K}-\epsilon_K .
 \end{aligned}
$$
标量侧三个等式均取等，且 $\sum_i m_q=D_q$，故
$0\le\sum_i\mathcal E(\nu_i)\le\Delta_a-\lambda\Delta_d-\eta\epsilon_K$，即 (2)。若 $\Delta_a=0$ 且 $\Delta_d,\epsilon_K\ge0$，必有 $\Delta_d=0$ 且每个 $\nu_i$ 都是 $\nu_*$ 的伸缩，尺度 $\xi_i\ge0$ 满足 $\sum_i\xi_i^q=1$。故 $\sum_i m_K^{q/K}=D_K^{q/K}$，亦迫 $\epsilon_K=0$，不论 $\eta$ 是否为零。

## 4. 应用于严格三射线最坏点

采用 [L17a §1](L17a-dual-moment-large-spectrum.md) 的上、下界各自最坏点及归一化。这里 $r$ 是 **$H$ 本身的谱比**，不是幂后的比率。上界 $p=2q/(q-1)$ 用 $A=(TT^*/\gamma)^{1/(q-1)}$，$H=(C_p(T)C_p(T)^\top)^{1/(q-1)}$；下界 $p=2q/(q+1)$ 在二式中均改为 $1/(q+1)$。各自再同除以 $H$ 的最大谱值。在两侧均有短行配平、$\epsilon_K>0$；下界的这条严格号源于带符号对偶各槽的范数上界，不是上界极值假设。三条独立标量列外积使 $\mathcal D_q(A)\le\mathcal D_q(H)$。

* 只要另有 $\Delta_d\ge0$，取 [L17](L17-skew-support.md) 中对 $(q,r)$ 选出的 $a=(q-u)/2$，其中 $1<u<q-2$。该稿 §3 给 $\Delta_a\le0$。故对任意 $q>3$，短行满足 (1) 即可排除三射线严格最坏点。这个检验依赖实际谱比，$a$ 由单调标量方程唯一确定；$r\downarrow0$ 时 $a\to1$，因而 $\gamma_0\to0$。这最后一个极限不允许把任意更小的 $c\to0$ 自动并入。
* 上界 $4<q\le8$，由 [U63](U63-cancelled-mass-half-power.md) 及 [U05](U05-cross-gap.md) 已有 $\Delta_d>0$；$q=4$ 用 [R10](R10-continuous-upper-wy.md) 或 [U57](U57-paired-Schur-potentials.md)。特别对 $4\le q\le6$ 可另取 $a=q/3$，这时 [L19](L19-two-channel-support.md) 强迫 $\Delta_a<0$，与 (2) 冲突。$c\ge1$ 用 [U64](U64-cubic-row-transfer.md) 的半幂转三分幂，故这段指数上**任意** $0<r<1$，只要
$$
        c\ge\frac{\Gamma-r^{q/6}}{1-\Gamma r^{q/6}}
        \quad\text{（此处 $\Gamma$ 取 $a=q/3$）},
$$
就排掉这种严格最坏点；更简单的充分条件为 $c\ge(q-3)/(q-2)$。这是上界三射线的结论。
* 下界 $4<q\le6$，在 [L20e](L20e-balanced-common-cut.md) 的记号下，$\rho=r,\ t^2=r^{q/2}$，故其平衡权条件恰为 $c\ge1$。它与这里的失衡侧在 $c=1$ 衔接，但**不提供** $c<1$ 时的全域半幂比较。仅在另有半幂输入的子域可用本篇向下延展。例如 [L20a](L20a-half-power-row-shifts.md) 在 $t\ge9/20$ 的任意权、或 $t\ge2/5$ 且 $t^2+w(1-w)(1-t^2)^2\ge(49/100)^2$ 时提供该输入。下界 $q=4$ 已由 [L19-final](L19-final-lower-three-halves-to-eight-fifths.md) 另证。

以上所有桥均不排除一般两列，不宣称其余谱权已有全角证明。
