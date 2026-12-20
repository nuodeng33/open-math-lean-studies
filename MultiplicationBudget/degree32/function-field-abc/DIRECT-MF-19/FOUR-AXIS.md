# 任意一般高部上的四次槽全轴及整纤维命中点

沿 [G 切口页](FOUR-CUTS.md) 的记号，首一中心化 \(Y=S^2+R\)。
本页的高度为 \(u=S_4\)，其余平方根标签与余式暂取一般实数。
所有结论使用[上游校正的实有向数](https://github.com/nuodeng33/open-math-lean-studies/blob/ebd7f53001554bc0566b20fc881f3adabeaf2797/MultiplicationBudget/degree32/synthesis/a-index-audit.md)。
\(I_A\ne0\) 的一般目标至少有 \(2|I_A|\) 个有序正则 A 真逆。

**定理。** 固定一般的 \(S_3,S_5,\ldots,S_{14}\)，有至少两个不同实高度
\(S_4\)，在每个这种高度上，**全部 \(Y_0,\ldots,Y_{18}\) 同时任意**
均在真实 A 六乘像的欧氏闭包内。高度可以不看任何一个低标签选定。
它们来自一条 56 次不可约式的实根，每一个实根都有效。
对固定的其余一般完整标签，还有 \(\nu\) 至 \(3\nu\) 个 G 组高度，
其中 \(\nu\le9\)。两组互异，总数最多 83。
前一组使无序有向数恰跳一，后一组恰跳二，任何相邻两开段中至少一个全在闭包内。
这里的跳点只追踪有向数，未作全部实原像随高度变化的分类。

## 1. 五个实端

沿[原 51 点公式](https://github.com/nuodeng33/open-math-lean-studies/blob/ebd7f53001554bc0566b20fc881f3adabeaf2797/MultiplicationBudget/degree32/synthesis/a-ray-index.md)
取 \(P,Q,D,B_0\) 为 `a_index_zero.py` 的 `pp,qq,dd,bb`。
本页 \(B_0\) 只用于这组四式。置
\[
 W=B_0-4lD,\qquad Xf=P_a f_l-P_l f_a,\qquad D=D_0+2u .
\]
\(P,W,D_0\) 都不读 u。原射线页所用 \(B_0-(2l+\delta)D\) 另有用途，
其端点符号不沿用到这里。记
\[
 d=-8[v^9]\sqrt{v^{16}S(1/v)} .
\]
在曲线 \(P=0\) 上用 X 定向。因 \(S_6\) 在 P 中仅给常平移，
一般时曲线光滑。确切地，每个临界分量上的未平移值为常数，
只须避开有限个临界值。取 \(a=v l^2\)，则 \(P,D,W\) 的
\(l^{10},l^{12},l^{13}\) 系数依次为
\[
\begin{split}
 F&=8v(14v^4+140v^3+140v^2+28v+1),\\
 G&=8v^2(42v^4+112v^3-350v^2-224v-19),\\
 T&=32v^2(182v^4+154v^3-140v^2-42v-1).
\end{split}
\]
F 有五个简单实根。按从小到大的四个负根，\((F',G,T)\) 的符号为
\[
             (+,+,+),\quad(-,-,-),\quad(+,+,+),\quad(-,-,+).
\]
第五根 \(v=0\) 有 \(F'(0)=8\)，在 \(1/l\) 中隐式提升至九阶，给出
\[
 D=d\,l^3+O(l^2),\qquad W=\tfrac12 d\,l^4+O(l^3).                  \tag{1}
\]
[有理复算](four_axis.py) 用上游四式核对这些符号和首项。
下文一般情形 \(d\ne0\)。P 关于 a 为五次，首系数常数 112，
故 \(|l|\) 有界时 a 也有界，上述五对端已穷尽全部无穷方向。

## 2. 五十六个高度

把 \(W\) 乘法视为模 P 的秩五自由模上的线性变换，其行列式是
五个 a 根处 W 之积，按 (1) 次数为 \(4\cdot13+4=56\)。
在一元多项式环上取 Smith 标准形给出 \(P=W=0\) 的仿射长度 56。
解 \(S_6,S_3\) 的常数主元是 \(-2,2\)，故这一关联簇不可约，
一般几何纤维 56 点且横截。给各点 \(\lambda\) 配上高度
\[
                u_\lambda=-D_0(\lambda)/2 .
\]
此时 \(P=D=B_0=0\)。反之该三式的任何解都从这里得到。
[上游三角图 §3](https://github.com/nuodeng33/open-math-lean-studies/blob/ebd7f53001554bc0566b20fc881f3adabeaf2797/MultiplicationBudget/degree32/synthesis/a-vertical-degree.md)
证明三式图到其像双有理。因而高度生成整个 56 次域扩张，
一般 56 个值两两不同，实高度只来自实点。与 [G 切口 §4](FOUR-CUTS.md)
的 27 次不可约式也无公共根，二者在同一其余标签的函数域上考虑。
前一个扩张添入额外独立标签保持次数。

截断曲线到 \(|l|\le L\)，L 充分大。每条定向弧上实函数的
简单过零导数符号之和是两端符号之差的一半，闭分量给零。
对 W 求和时，四条非零斜率的出入端合计
\(\sum\operatorname{sgn}(F'T)=2\)，零斜率的两端符号相同。
对 DW 求和时，前四条合计
\(\sum\operatorname{sgn}(F'GT)=2\)，第五条由 (1) 再给 1。
用 \(D=0\) 时 \(W=B_0\)，且 \(W=0\) 时 \(D=2(u-u_\lambda)\)，得到
\[
 \sum_{\lambda\ {\rm real}}\sigma_\lambda=2,\qquad
 \boxed{\displaystyle L_{51}=3-
       \sum_{\lambda\ {\rm real}}\sigma_\lambda\operatorname{sgn}(u-u_\lambda)},
 \qquad \sigma_\lambda=\operatorname{sgn}(XW)(\lambda).             \tag{2}
\]
特别 \(L_{51}(-\infty)=5,\ L_{51}(+\infty)=1\)，
这里指两端的最终常值。过 \(u_\lambda\) 时 \(L_{51}\) 跳
\(-2\sigma_\lambda\)。至少两个 \(\sigma_\lambda=1\)。

## 3. 全部有向数与覆盖

用 [G 切口 (1)–(4)](FOUR-CUTS.md) 的 \(U,V,h,N,E\)，
记其二次式为 \(P_G=H S_{14}-S_{13}p^2\)。
\(n_B\) 数 Laurent 留数 B 的实根。置
\[
 I_0=11+a_s-n_B/2+\chi+
       (J_5-\operatorname{sgn}R_{14}+J_6)/2+Z_9-hU.
\]
这里 \(a_s=\operatorname{sgn}(d\tau)\)。
\(I_0\) 与 u 无关。特别九次组只读到 \(S_5\)。
代入上游有向数，得到任意一般高度上的整数
\[
 I_A=I_0+\frac12\sum_\lambda \sigma_\lambda\operatorname{sgn}(u-u_\lambda)
     +\sum_{N(p)=0,\ p\in E}\operatorname{sgn}(P_G N')
       \sum_{T_p(t)=0}\operatorname{sgn} T_p'(t)
                        \operatorname{sgn}(u-U_p(t)).                \tag{3}
\]
只取实点。G 组内和的每个切口使 (3) 跳 **二**，而 56 组内
每个实高度使它跳 **一**。所以在所有实际切口处，左右至少一侧
非零。两端依次为 \(I_0-(1+hV), I_0+(1+hV)\)。
若 \(1+hV\ne0\)，至少一端有 \(|I_A|\ge|1+hV|\)。

同一开段的一般点有相同有向数，非零时该开段全在实像闭包中。
两侧逼近也覆盖切口本身。56 组的高度不读 \(S_0,S_1,S_2,R\)，
故先在每个固定一般高部让低标签取稠密一般值，再用闭性取全部实低值。
这里使用完整目标空间的闭包。普通 \(Y_{19},\ldots,Y_{30}\) 与
\(S_3,\ldots,S_{14}\) 的三角互定见[整纤维页](FULL-FIBER.md)。
结论没有保证任意指定的高度都有实逆。

## 4. 复算

在本目录用 Python 3.12、SymPy、python-flint 和含固定上游提交的 Git 检出运行
`python -B four_axis.py` 与 `python -B four_cuts.py`。
前者另作两个有理特化，用二元结式与实根隔离求 (2) 右边，
同五阶乘法矩阵的 Cauchy 指数对照。后者复核其余切口和两端公式。
证明使用经典实定向及有理运算，未做端到端 Lean。
