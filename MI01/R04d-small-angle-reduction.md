# R04d：短行谱锚与退化 Hermite 桥的直接拼接

**推论。** 若 $p\downarrow3/2$ 时仍有 [R04b](R04b-lower-short-row-reduction.md) 所取的三条独立射线严格下界全局最坏点序列，记 $r$ 为 $C=C_p(T)$ 的次、首奇异值比；首左单位向量写成 $h=(u,v)^\top$，交换两行使 $u\ge v>0$。则
$$
             r\to0,\qquad v=o(r^{p/2}).                     \tag{1}
$$
这是对**极值序列**的必要条件，不把它施加在任意实际违例上。已经有三条独立原列外积时，下述推导本身只用 R04a、R04c、L15 和 L05，不依赖 Davis 的符号分类；从一般违例取到该极值的步骤见 R04b。以下为经典推导，未 Lean。

由 [R04a](R04a-uniform-lower-orthogonal.md) 得 $r\to0$。令
$$
 b=r^{2-p},\qquad t=p/(2-p),\qquad K=t-1,\qquad
 \sigma=r^{p-1}=b^{K/2},\qquad \tau=r^{p/2}=b^{t/2}.
$$
可限制 $3<t\le7/2$。在 [R04c](R04c-weighted-polar-anchor.md) 的首奇异值一归一化中，$H$ 的两谱值为 $1,b$，$S=H^t$，$\operatorname{tr}P=\operatorname{tr}S=1+\tau^2$。转换为 [L15](L15-degenerate-hermite.md) 记号，
$$
 U=\sqrt P/\sqrt{1+\tau^2},\quad T_0=\sqrt S/\sqrt{1+\tau^2},\quad
 V=U-T_0\otimes Z,\quad \Delta_{15}=\Delta_{\rm R04c}/(1+\tau^2).
$$
因为 $\mathcal C$ 为 $t$ 次齐次，改短行为投影 $\Pi$ 不改变交叉迹（两侧互为共轭，交叉迹为实数），故最后一式准确成立。$T_0$ 的谱比即 $\tau$，首谱投影为 $hh^\top$，于是 L15 的 $w=v^2,\ d^2=u^2v^2\in[v^2/2,v^2]$。

若 (1) 失败，存在固定 $a>0$ 及子列使 $v\ge a\tau$。R04c (1) 给同一个 $Z$ 与同一个行酉规范下的估计
$$
             \|V\|_2^2\le C_a\,\frac{b^K}{v^2}\,\Delta_{15}.
$$
因此 L15 (1) 的两个量**同时**满足
$$
 \begin{aligned}
 b\|[V,\Pi]\|_2^2 &\le4 b\|V\|_2^2
       \le4C_a\frac{b^{K+1}}{v^2}\Delta_{15}
       \le 4C_a a^{-2}\Delta_{15},\\
 d^2\|V\|_2^2&\le C_a b^K\Delta_{15}.
 \end{aligned}
$$
常数依赖固定 $a$，并不沿序列增大。由 L15 (2) 和 [L05](L05-three-ray-lower-bound.md) (7)–(8)，
$$
 0\ge\mathcal D_t(W_{15})-\mathcal D_t(H_{15})
     \ge\big[K-C(1+C_a\max(1,4/a^2))(t-3)\big]\Delta_{15}>0
$$
对充分靠近 $3/2$ 的指标矛盾。这就证明 (1)。

**剩余小角的含义。** 真梯度 $J_p(C)$ 的行 Gram 在首谱为一的尺度是
$hh^\top+\sigma^2 (v,-u)^\top(v,-u)$。故在 (1) 下梯度的短长行比为 $(1+o(1))\sigma$，梯度行余弦为 $(1+o(1))v/\sigma=o(\sqrt b)$。这不等价于原表行余弦趋零，因为原表的次奇异值比是 $r$，而 $r^{p/2}/r=b^{-1/2}\to\infty$。**尚未排除** $v/\tau\to0$；上式不对这一支使用无根据的统一常数。
