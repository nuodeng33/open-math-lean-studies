# R13a：保留半幂余量，在频率碰撞处把小谱窗接到 $3+\sqrt3$

**定理。** [R13](R13-long-row-short-spectrum.md) 开头的上界三射线严格全局最坏点小谱比排除，对
$$
                        9/2\le q\le 3+\sqrt3
$$
也存在统一的正阈值。与 R13 合并得到 $4<q\le3+\sqrt3$，即 $2(3+\sqrt3)/(2+\sqrt3)\le p<8/3$，其中 $p=2q/(q-1)$。仍非对具有相应压缩谱比的任意输入作直接比较，也未处理两列或中间谱。经典证明，无数值阈值、无 Lean；不使用下界端的 $p=8/5$ 结论。

## 1. 长行变分在尺度临界点仍有效

全用 R13 §1 记号，仍按 $\lambda_{\max}(H)=1$ 归一，$r=\lambda_{\min}(H)$，$d=q/2,\ K=q-1$。当 $w>r^d$ 时已由 [U64](U64-cubic-row-transfer.md)、[U63](U63-cancelled-mass-half-power.md) 与 [L19](L19-two-channel-support.md) 排除；现在令 $0<w\le r^d$。取
$$
 a=2,\qquad b=q-2,\qquad u=q-4,\qquad\Lambda=3/2.
$$
此时 R13 (3) 的 $u<1-1/K$ 在右端变成等号；其余严格条件均有一致余量。核对唯一需改的极点估计。R13 (5) 给出
$$
 h=\frac{K(K-2)}{K-1},\qquad h-d=\frac{q^2-6q+6}{2(q-2)}\le0,\quad
 B=(K/3)^{K/(K-1)}\ge7/6 .
$$
因此 $L=B r^h\ge(7/6)r^d$，$I_0/L\le (6/7)(1+r^{K-d})$。对充分小 $r$，有 $0<T_0<L<1$，而 $J/T_0=(1-I_0/L)/(D-T_0/L)$ **一致离零**，且由 $w>0$ 严格小于一。无需声称此比趋于一。R13 (6) 的第二项权满足
$$
 \eta=O(r^{K+d-2h}),\qquad \eta r^{1-a}=O(r^{d-2})=o(1).
$$
低端的 $g_{J/T_0}$ 对任何列出的参数在有界非负区间一致有界，并在正紧集有一致二阶导数界；割点可去。这正是 R13 §2 所需，故其 (7)–(8)、两尺度之间及无穷端的检验、齐次凸变分全部保留。得到
$$
 \Delta_2\ge\kappa\Delta_d,\qquad
 k:=\frac1{1-\kappa}=\frac{3q}{2(q-1)}+o(1).
 \tag{1}
$$
极限的 $k$ 在 $[1.9,2]$ 内，故取足够小的统一 $r$ 后可要求 $9/5<k<21/10$，即 $4/9<\kappa<11/21$。注意此处 $k$ 就取 (1) 的**实际值**，非仅其极限。

## 2. 在 $a=2$ 合并两项频率

把 L19 的第二核改为
$$
       W_\circ=k W_2-(k-1)W_d .
$$
由 (1)，$\Delta_\circ\ge0$。对固定 $(r,q,k)$ 解双切
$$
      L_q(1,x)-\alpha W_1(1,x)-\beta W_\circ(1,x)
                         \quad\text{在 }x=r\text{ 值与导数为零}.       \tag{2}
$$
求导时固定 $k$。在 $x\downarrow0$，
$$
 L_q(1,x)=K-2x-2x^2+o(x^2),\quad
 W_1(1,x)=1-x+o(x^2),\quad W_\circ(1,x)=1-kx^2+o(x^2),
$$
且相应导数余项 $o(x)$ 一致，因 $d\ge9/4,b\ge5/2$。故如 R13 §3，$\alpha\to2,\ \beta-(q-3)\to0$，解唯一。记 $A_2=\beta k-2$，有 $\liminf A_2\ge(3/2)(9/5)-2>0$，由 (2) 两式分别得
$$
         2-\alpha=2A_2r+o(r),\qquad K-\alpha-\beta=A_2r^2+o(r^2)>0.
$$
故 (2) 的函数在 $x=0$ 严格正。对角 $x=1$ 二阶系数为
$$
 \frac{q(q^2-1)}6-\alpha(q-1)
     -\frac{\beta}{4}\left(q^2-ku^2\right)
   =\frac{q-3}4\left(\frac{3q}{2(q-1)}(q-4)^2
                        -\frac{(q-2)(q-4)}3\right)+o(1)>0 .
$$
严格性等价于 $9q(q-4)>2(q-1)(q-2)$，即 $7q^2-30q-4>0$，在 $9/2$ 成立且往后递增。

如 L19 (3)，取 $x=e^{-2v}$，将 (2) 的函数乘 $2\sinh v$ 并除以 $2x^{q/2}$。因 $1+u=q-3$，奇指数和的降序频率与 $\sinh$ 系数为
$$
 \begin{array}{c|ccccc}
 \text{频率}& q+1&q-1&q-3&1&1-u\\ \hline
 \text{系数}&K-\alpha-\beta&2\alpha+\beta-q-1&
               \beta k-\alpha&-2\beta(k-1)&\beta k .
 \end{array}
$$
这已合并碰撞频率，其余严格分开。符号为 $+,-,+,-,+$；第二项是 $(\alpha-2)-(K-\alpha-\beta)$。非零十项实指数和的实根至多九个（含重数）。在 $v=0$ 三重，在 $\pm(-\log r)/2$ 各至少二重；正轴两端同号为正，若再有正根或该双根增阶，正根总重数至少四，反射后总根数至少十一。故 (2) 的函数在正轴全域非负，零端也成立，齐次性与对称性给出两变量全域下支撑。

最后按 L19 §3 的谱对求和，得到 $\mathcal D_q(A)-\mathcal D_q(H)\ge\alpha\Delta_1+\beta\Delta_\circ>0$，与 [U04](U04-three-column-curvature.md) 矛盾。

**方法边界。** $q>3+\sqrt3$ 时 $a=2$ 给 $h>d$，仅靠 $w\le r^d$ 不能保证 $I_0<L$。若改 $a>2$ 且 $b,d>2$，(2) 中 $W_\circ$ 的零端 $x^2$ 项消失，从而 $K-\alpha-\beta=-2r^2+o(r^2)<0$。这否定相应的全轴双切下支撑，不否定原题。
