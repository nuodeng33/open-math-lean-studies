# J44A 归因补记：高四行指标已有，勿重复计入

固定上游版本 `ebd7f53001554bc0566b20fc881f3adabeaf2797`。本补记与 [J44A](README.md) 合读，不改变原公式、脚本或已核验提交。

* [a-shift-high.md：定理与坐标](https://github.com/nuodeng33/open-math-lean-studies/blob/ebd7f53001554bc0566b20fc881f3adabeaf2797/MultiplicationBudget/degree32/synthesis/a-shift-high.md) 已给 A 位移七行、斜率关系和二次式 \(E_0\)。
* [a-quadric-infinity.md §§1–3](https://github.com/nuodeng33/open-math-lean-studies/blob/ebd7f53001554bc0566b20fc881f3adabeaf2797/MultiplicationBudget/degree32/synthesis/a-quadric-infinity.md) 已给光滑二次面上的四次驻点势、无穷远的两个单零与两个三重零，以及单叶总指标 \(-4\)、双叶每片 \(-1\)。J44A §4 用共同对数势重推；**不是新指标、独立次数或完整 A 图的度**。
* [a-real-finite-flag.md](https://github.com/nuodeng33/open-math-lean-studies/blob/ebd7f53001554bc0566b20fc881f3adabeaf2797/MultiplicationBudget/degree32/synthesis/a-real-finite-flag.md) 已处理指定高标签保持代数独立的目标除子上，实有序侧 \(K>0\)、有限 \(a,b\) 的正规位：\(K\) 为单位、位移坐标整且该位对实定向计数的跳量为零。它还检查了此处固定开旗条件没有处理的 \(K\) 向零、无穷的可能性。

直接对照：旧符号加下标 o，取 \(B_o=[S/e^2]_{-1}\)。在 J44A (1) 中，
\[
 K=q^2,\quad T_o=h,\quad(p_o,q_o)=(-u,-v),\quad
 (u_o,w_o)=q(R,S'),\quad \ell_o=(KB_o+(R_0)_{15})/(2h)-qw .
\]
将 \(T=T_c+eW/q\bmod E\) 代回旧位移定义即得这些式子，因 \([S/e]_+\equiv T_0+C+(S_{12}-ad)H\bmod E\)。从而 \(L_o-q_o u_o-p_o w_o=q\sigma\)，配方得 \(E_0=K(Q(W)-Q_A)\)。计数范围重叠，不能相加。

相较上述三页，本包另外提供的是：从 A/B/C 同一对数势还原高行；在 (1) 任意紧旗域对**允许目标一起变化**的四低槽全线给出双向的实射影关联闭包，含 \(Q_A=0\) 与斜率逃逸；把 \(s^2\) 的方向与 B/C 法向在 \(h=0\) 的吻合写入同一坐标。既不声称覆盖无守卫旗域，也不声称 B/C 已补齐或联合实像已稠密。
