# L21a：失衡小权的单参数伸缩，低指侧全半幂比较

**定理。** 固定任意两个有限输出维数，允许所有有限列数与相容矩形块宽度，实、复均可。对 $4\le q\le6,\ p=2q/(q+1)$ 的严格下界全局极小点，用 [L20a](L20a-half-power-row-shifts.md) 的 $W,H$ 及任一行投影 $P$，有
$$
 \Delta_{q/2}:=\operatorname{tr}P W^{q/2}(I-P)W^{q/2}
  -\operatorname{tr}P H^{q/2}(I-P)H^{q/2}\ge0 .                 \tag{1}
$$
无需三射线，不预设标量梯度符号。由此及 [L22](L22-sixth-lower-long-poles.md)，在 $p=12/7$ 不能有三个独立标量列外积，**未排除一般两列**。对于一般 $4<q<6$，(1) 也不自动给出 L19 需要的三分幂。经典推导及仿射外包，未 Lean。

## 1. 覆盖归约

记 $S=C_p(T)C_p(T)^\top,\ W=(TT^*/\gamma)^{1/(q+1)},\ H=S^{1/(q+1)},\
 \gamma=\|TT^*\|_{q/(q+1)}/\|S\|_{q/(q+1)}$。两端同除以 $H$ 原最大谱值，设其谱为 $1,\rho$，短行顶谱权 $0<w\le1/2$。
置
$$
 t=\rho^{q/4},\quad r=t^2,\quad d=2/q,\quad m=2+d,\quad n=2-d,\quad
 \kappa=2m,\quad s=t^m,\quad T_0=s^2,\quad c_*=\frac w{(1-w)r}.
$$
$H$ 的端部退化由严格全局最坏性排除，见 [L05](L05-three-ray-lower-bound.md) §§1–2；(1) 等价于 $Y=W^{q/2}$ 的一次交叉平方比较。

* $c_*\ge1$：按 [L20 总引](L20-index-balanced-three-rays.md) 的图表，只取各图的半幂结论，不用其最后的三射线假设。所有图均含 $q=4$。
* $c_*\le1,\ t\le 1/200$：[L21](L21-small-spectrum-low-weight.md)。$t\ge9/20$ 任意权用 L20a 图 3。
* 下文仅补 $0<c_*\le1,\ 1/200\le t\le9/20$。图表的交界任选一整张图。

## 2. 一次参数化同时照顾 $w\downarrow0$ 及 $\sqrt t$ 尺度

沿用 [L20b](L20b-middle-pole-tangent.md) 的有限伸缩变分 $\phi_i(x)=(x^m-i^{2d}x^2)/(x^m-i^{2m})$，$x$ 为 $Y$ 的谱值。设短行移位为 $a$，长行为 $b=[r+w(1-w)(1-r)^2]/a$。短行的正差商证书由 L20a 图 1、2 给出；长行用

图 | $t$ | $a$ | $\nu$
---|---|---|---
0 | $[1/200,2/5]$ | $13/20$ | $17/10+3t^2$
1 | $[2/5,9/20]$ | $49/100$ | $16/5$

定义
$$
 J=\frac{w(1-T_0)}s=\frac{c_*}{t^d}\frac{1-T_0}{1+c_*r},\qquad
 c^\kappa=\frac{\nu}{J+\nu},\quad y=ct,\quad
 V^m=\frac{1+\nu s}{s+J+\nu},\quad L=\sqrt{t/V},\quad k=t/L .
$$
则
$$
 L^\kappa=\frac{T_0+w(1-T_0)+\nu s}{1+\nu s}\in(T_0+w(1-T_0),1).
$$
代入 L21 §1 的两极关系即得真实长行的可用变分
$$
 F=\phi_L+\xi k^4\phi_y,\qquad
 \xi=(c^\kappa)^{-d/m}\frac{J}{J+\nu}
     \frac{(1-c^\kappa T_0)(1+\nu s)}
          {[1-s(s+J)](1-sV^m)} .
$$
这里 $0<y<t<L<1$；使用 $1-c^\kappa=J/(J+\nu)$ 不除 $w$。当 $w\downarrow0$ 时 $c\to1$，该公式合流，且副项权趋零。闭盒包含 $w=0$ 仅为验算方便，不把它当作实际最坏点。

## 3. 两个切点的全谱验算

置 $z=\sqrt x$。记 $q_F,K_F$ 和 $R_{F,\ell}$ 如 L21 §1，$Z$ 为 [L20c](L20c-complementary-paired-window.md) §1 的互补压缩变分，参数 $M=w+(1-w)t^{2n},\ j=M^{1/(2n)},\ a_0=t/j$。逐盒使用下列两种之一：

* $q_F>0$，直接验证 [L18 (7)](L18-paired-lower.md) 的 $\Pi_{F,b}\ge0$，与短行配对；
* $q_F>0>q_Z$，验证 $f=q_F Z-q_Z F$ 在同一切口上的 $R_{f,\ell}(z)+K_f(z+\ell)^2\ge0$。此时 $q_f=0$，不再需要短行。

具体外包与 [R12 (3)](R12-long-row-compact.md)、L20b §§2–3、L20c §2 原式对应。两个区域均取 $z\le 3L/5$ 时 $\ell=t$，$z\ge3L/5$ 时 $\ell=1$。在 $t$ 处，L20b 的双因子式中主极比 $k$、倒序、增益 $V^2$，副极比 $c$、正序、增益 $V^2\xi$。在 $1$ 处两者均正序，极比分别 $L,y$，增益 $1,\xi t^2V^2$。以上增益是乘在 L20b 的 $H_0$ 上；低端的 $c=1$ 以同文的双曲级数计算。Z 逐项按 L20c 的表，对 $x^d$ 的切余下界取 $-(1-d)\ell^{2d-2}$。

乘正分母后用反序平移 $5k/3$（低段）及平移 $3L/5$（高段）检查正半轴。相消式中低段原常项或高段原最高项包络触负时，可先单独检查该项除去非负分母系数后的符号，即低段 $f'(r)-f(r)/r+rK_f$，高段 $K_f$。成功则将对应的通分分子系数保守置零，如 L20c §2。正轴上分母均正，即使 $d=1/2$ 退化亦然；$z=0$ 由连续性得。这给出 (1)。

## 4. 重放

[check_l21a.cpp](check_l21a.cpp) 与 [check_r12.cpp](check_r12.cpp) 同目录，按首行命令执行。C++17，IEEE binary64 最近舍入、断言开启、不用 fast-math 及乘加融合。仿射外包用 [R12 §4](R12-long-row-compact.md)、[π 澄清](R12-erratum.md) 和 L20b §3。三轴直接为表内的 $t$、$c_*\in[0,1]$、$d\in[1/3,1/2]$，不剪枝，不按浮点点值判断。

图 | 纯 F 叶 | 相消叶 | 最大深度
---|---:|---:|---:
0 | 972579 | 55739 | 26
1 | 689705 | 0 | 23
