# 厚化检验 XII　未达到临界厚度时，全体高次带号输入都看不见

沿用 [IX](./jets-IX.zh.md) 的双平面 $X=S^{21}$、交叉分歧除子 $D$ 及 $\chi$。仍为绝对 $\mathbb Q$ 微分。这里把 IX 的非单射结论加强成**整个箭头为零**。没有要求系数形式含有双平面定义域的超越基。

写 $A=\Omega^\bullet_{X/\mathbb Q}$，$\widehat A$ 为沿 $D$ 的完成，$F_X^a=A^{\ge a}$，$F_m^a$ 为沿 $mD$ 完成的第 $a$ 份导出 Hodge 过滤，$L_m(a)$ 为低次核
$$
 L_m(a)^j=\Omega^j_{X/\mathbb Q}(-m(a-j)D)\quad (0\le j<a).
$$
对 $m\ge1$，考虑
$$
         r_{m,a}:\mathbb H^{2a}(F_X^a)^\chi
                      \longrightarrow \mathbb H^{2a}(F_m^a)^\chi .
$$
则
$$
\begin{array}{c|cc}
 a & r_{m,a}=0 & r_{m,a}\text{ 单射}\\\hline
21,\ldots,39& \varnothing&m\ge1\\
40&m=1&m\ge2\\
41&m\le3&m\ge4\\
a\ge42&\text{全部 }m&\varnothing
\end{array}
$$
$a<21$ 源为零。单射列由 IX，此处只证零列。所说是整个带号负循环环境输入的各权，未声称这些权都能由环境向量丛实现。

## 一　将零性也归到低次核

令 $K=\operatorname{fib}(A\to\widehat A)$。每份约化分支及其任意非空交都被至少一个换层逐点固定，故 $\widehat A^\chi$ 在取超上同调后为零。因此按 W1252、1253 的比较图，相容地有
$$
 \begin{array}{ccccc}
  F_X^a &\to & K &\longrightarrow & A^{<a}\\
   \downarrow&&\downarrow &&\Vert\\
  F_m^a &\to &L_m(a)&\longrightarrow & A^{<a}.
 \end{array}                                                       \tag{1}
$$
这里在先取导出全局截面和 $\chi$ 后读，且两行均为三角。确切地说，顶行先用 $K\simeq A$；下行先用 $F_m^a\simeq(A^{<a}/L_m(a))[-1]$。两者来自完整复形的纤维图。用 W1252 的同一大指数对数复形给 $K$ 取代表，向 $L_m(a)$ 为低次自然映射。

按基域形式数 $b$ 过滤 $A^{<a}$，相对上同调 $\chi$ 只有第 42 次，Hodge 型为 $(21,21)$。低次商有贡献要求 $a-b>21$，因此总次数至多 $a+20$。若 $a\ge22$，则 $2a-1>a+20$。在第 $2a$ 次，两行的左箭头都是同构，故检测**零性**也可以直接用中间竖箭头。这一步不能仅由上行单射推出。

## 二　高次携带的基域微分

用同一大指数对数复形同时给 $K$ 与 $L_m(a)$ 取基域微分数的降过滤。前者在所需总次数 $2a$ 唯一可能的基域次数是
$$
                         s=2a-42 .
$$
故源类有代表在基域次数至少 $s$ 的过滤中。目标在基域次数 $b$ 的分次是
$$
 \Omega^b_{\mathbb C/\mathbb Q}\otimes
       L_{m,\mathbb C}(a-b)[-b],
$$
低次核下标非正时视为零。这里右侧为相对 $\mathbb C$ 微分。对 $a\ge42$，有 $s\ge a$，目标过滤直接为零。

对 $a=41$，$s=40$。目标只有 $b=40$ 这一项需看。相对映射是
$$
 H^{42}(K_{\mathbb C})^\chi
                 \longrightarrow H^{42}(\mathcal O_X(-mD))^\chi.
$$
当 $m\le3$，按 VI 第一节，整个一维源被杀掉。因此绝对映射也为零。

对 $a=40$，$s=38$。当 $m=1$，$b=38$ 的相对箭头是
$$
 H^{42}(K_{\mathbb C})^\chi
         \longrightarrow \mathbb H^{42}(L_{1,\mathbb C}(2))^\chi ,
$$
由 IX 第三节为零。还可能出现的更高过滤只有 $b=39$，此处相对目标为
$$
                     H^{41}(X,\mathcal O_X(-D))^\chi=0 ,
$$
由丰沛负扭消失即得。故无论从 $b=38$ 的零性升高过滤时可能出现何种非平凡联络项，都无法在所需总次数留下贡献。证明完毕。

各 $a\ge21$ 的源不为空。它是带水平基的
$H^{2a-42}_{\rm dR}(\mathbb C/\mathbb Q)\delta$，用相应份数的独立对数微分即可检出。独立性由有理函数域上逐次留数及向有限扩张取迹给出，额外的纯超越变元可先泛代入消去。这和 VI、VII 中取特定底形式来构造非环境整输入是两个不同的问题。
