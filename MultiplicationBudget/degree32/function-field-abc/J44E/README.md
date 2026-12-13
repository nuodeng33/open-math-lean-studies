# J43/J44：把 A 和 C 都化到球面切丛；共同缺口迫使哪些端彼此连通

**先标边界。** 这不是已证联合稠密或共同开缺口。目标按首一中心化，取公共有限 étale 开集内的一般实点；要排除开缺口，足以排除各标签对有理数代数独立的点。这里用同一个目标，给出 A 的**可变二维截面**。其任一紧分量上的非零方向度都足以保护整条第三次项直线；不要求全图固有。若三图同时无逆，则对每一种允许的切面，都有一个非紧连通端迫使两个相反方向的投影逃逸相接，且有下述定向流量下界。它不是普通符号总数的改名：整图总数可以为零，关键在**各连通片、各个端**能否分别抵消。

**输入归因。** 固定 [上游综述](https://github.com/nuodeng33/open-math-lean-studies/tree/ebd7f53001554bc0566b20fc881f3adabeaf2797/MultiplicationBudget/degree32/synthesis)，下列链接均指该版本。使用 [位移七行](https://github.com/nuodeng33/open-math-lean-studies/blob/ebd7f53001554bc0566b20fc881f3adabeaf2797/MultiplicationBudget/degree32/synthesis/a-shift-high.md)、[二项式读出和定向](https://github.com/nuodeng33/open-math-lean-studies/blob/ebd7f53001554bc0566b20fc881f3adabeaf2797/MultiplicationBudget/degree32/synthesis/a-orientation.md)、[W 组定理](https://github.com/nuodeng33/open-math-lean-studies/blob/ebd7f53001554bc0566b20fc881f3adabeaf2797/MultiplicationBudget/degree32/synthesis/a-critical-potential.md)及其[小端](https://github.com/nuodeng33/open-math-lean-studies/blob/ebd7f53001554bc0566b20fc881f3adabeaf2797/MultiplicationBudget/degree32/synthesis/a-critical-zero.md)、[水平恒定](https://github.com/nuodeng33/open-math-lean-studies/blob/ebd7f53001554bc0566b20fc881f3adabeaf2797/MultiplicationBudget/degree32/synthesis/a-horizontal-index.md)。七行、W 组的非零和、有向数恒定均非本页新证。新步骤是将二项式改为与 [J07 的 C 截断度](../J07/README.md) 同型的切丛判据，把 W 的**全体有限根**用作可动截面的两个极点，给出乘积锚点、逐片恒等式和不遗漏有限逃逸值的端图。

## 1　先留三维，低四槽只用四个平移

写 \(Y=S^2+R,\ S=[\sqrt Y]_+,\ E=\langle1,X,X^2,X^4\rangle\)，自由低槽为 \(R_8,R_6,R_5,R_3\)。在
\((K,u,w,\ell,g,b,a)\) 上取 \(K>0\)。令 \(e=X^4+aX^2+bX\)，
\(D,Z\) 分别为 \(S/e,S/e^2\) 的多项式部去掉 E 槽，res 取负一次项。置
\[
 \begin{split}
 p=S_{14}-4a,\quad q=S_{13}-4b,\quad
 L=\ell\operatorname{res}(S/e^3)-(K\operatorname{res}(S/e^2)+R_{15})/2,\\
 d=L-qu-pw,\quad c=L+bu+aw,\quad
 F=KD-\ell Z+uX^6+wX^5+c X^3.
 \end{split}
\]
照上游取 \(Q_4=g,\ Q_i=e_i g+K^3(S_{12+i}-4e_i)/8-((F^2\bmod S)_{12+i}+K R_{12+i})/2\)（\(i=1,2\)），其它为零。
\[
 \begin{split}
 M=S+[F^2/S]_+/(2K)+g/K-K^2/8,\quad
 N=(K F+Q)/K^{3/2},\qquad r=K^3(Y-M^2+N^2),\\
 \pi_i=r_i-D_i r_{12},\quad J=r_{12}/K,\quad H=\pi_8+\ell J,\\
 (x,y,z)=(\pi_i-Z_i\pi_8)_{i=6,5,3}-J(u,w,c).
 \end{split}
\]
底 \(X_0\) 是下列四式的零集（这里 X 仍是多项式变量）：
\[
 (E_0,E_1,E_2,E_3)=
 (r_{11}/K^2,\ \pi_{10}/K,\ \pi_9/K,\ (\pi_7-2b\pi_{10}-2a\pi_9)/K).
\]
底与四低槽无关。四行再接 \(H,x,y,z\)，对 \(R_{11},R_{10},R_9,R_7,R_8,R_6,R_5,R_3\) 的主元依次为
\(K,K^2,K^2,K^2,K^3,K^3,K^3,K^3\)，矩阵下三角。故一般底为光滑三维流形，按上述源次序、先四行后纤维定向。全文的“一般光滑”由通用图上的独立主元和特征零一般光滑性；也可逐次对实半代数临界值用 Sard，再取其真代数闭包。

令
\[
 n=(u,w,d),\qquad m=(x,y,\widetilde z),\qquad
 \widetilde z=z-(q+b)x-(p+a)y .
\]
**一般底上处处 \(n\ne0\)，无需删 \(h=0\) 一类旗。** 通用底上 \(u=w=d=0\) 给三个独立限制（d 对 \(R_{15}\) 主元 \(-1/2\)）。其上 \(L=0\)，四行对 g 的导数为 \((0,2u,2w,2L)=0\)，所以还遗失整个 g 参数；投到冻结标签维数不足。

## 2　任意倾斜，正好只剩一个切向量

记
\[
 \begin{split}
 D_1&=uy-wx,\\
 C_1&=(u^2+w^2)\widetilde z-d(ux+wy),\\
 \Lambda_t&=(1+t)uy+(1-t)wx-dH .
 \end{split}
\]
其中 t 可取任意有理常数，或由底坐标和冻结高标签给出的无极点有理函数，系数有理；要求 \(t\ne\pm1\)。可同时用所有这样的选择。截面
\(\Sigma_t=\{P\in X_0:\Lambda_t=0\}\) 不含 \(R_3\)，是有向光滑曲面（空集亦可）：对 \(y,x,H\) 的主元向量不全零。取先 \(\Lambda_t\) 后曲面定向。

在此截面上求
\[
                   m\bmod\mathbb R n=0.                              \tag{1}
\]
等价于有实 j 满足
\[
    (x,y,z)=j(u,w,c),\qquad 2uwj=Hd.                                  \tag{2}
\]
这是旧二项式读出，未除 \(uwd\)。若三者非零，由原式 \(V=2uw/d,\ \nu=(u/V,w/V)\) 读回真有序正规式。其余点是允许整个目标变动时的实极限：依次扰动 \(u,w,d,H,j\) 保持二项式和 \(uwd\ne0\)。若 \(d\ne0\) 则解 H，若 \(uw\ne0\) 则解 j，余下可先取趋近的非零 H、j，再使 \(uw\) 足够小以令 \(d=2uwj/H\to0\)。用 \(R_{15}\) 恢复 d、八个主元恢复其余所需标签；最后可再扰动避开原门例外。因此 (1) 在一般靶上与 A 可解等价；在特殊靶上只按上述方向保证闭包，并非声称所有逃逸都在这个坐标里。

(1) 是 \(\hat n=n/\|n\|\) 拉回的 \(TS^2\) 上一截面。另一个天然切向量是
\[
                 k=((1+t)y,(1-t)x,-H),\qquad n\cdot k=0 .
\]
因而任意紧闭分量 B 上
\[
     2\deg(\hat n|_B)=\sum_B\operatorname{ind}(k)
                      =\sum_B\operatorname{ind}(m\bmod n) .           \tag{3}
\]
这是球面切丛的 Euler 数；在非横截情形用小扰动定义，非零仍迫出零点。故左端非零时对 **每个** \(R_3\) 都有 (2)，一般位置有真逆。方向为零的退化已在 §1 真正排除，不能在任意特殊高部照搬。

**乘积锚点。** k 的零点可不解读出 j：它们恰由 \(H=x=y=0\) 给出。在底上
\[
 r\equiv JF+HZ+xX^6+yX^5+zX^3 \pmod E .
\]
故此时 \(\widetilde N=N-J\sqrt K/(2K^3)\) 满足
\[
 Y=(M+\widetilde N)(M-\widetilde N)\pmod{\mathbb R[X]_{\le4}} .          \tag{4}
\]
不是用低多项式子空间做商环。反向求 (4)，M 首一十六次缺 15，\(\widetilde N\) 十二次、首项 \(\sqrt K>0\)、缺 11，另只要求
\[
 \widetilde N_{10,9}/\sqrt K=(S_{14}-a,S_{13}-b),\qquad
 \widetilde N_7/\sqrt K=S_{11}-a(S_{13}-b)-b(S_{14}-a).
\]
去掉半差常数得 N，取 \(\ell,u,w\) 使 \(F_{8,6,5}=(\sqrt K N)_{8,6,5}\)，再取 \(g=K^{3/2}N_4\)。平方根多项式部给 \(M=S+[N^2/S]_+/2-K^2/8\)；15 行定 \(F_3\)，14、13 行定 \(Q_2,Q_1\)，恰为上式。余差模四次以下是 N 的倍数，故四行和 \(H,x,y\) 消失。锚点权为
\(\operatorname{sgn}((1-t^2)\det\partial(E_0,\ldots,E_3,H,x,y))\)；因 \(d\Lambda_t=n\cdot dk\) 在锚点成立，且 k 对 \(H,x,y\) 的行列式为 \(1-t^2\)。

## 3　W 两极、真逆和每个分量自己的符号

把 \(D_1,C_1\) 看成截面上的二维实向量。其零点恰分两种：

* **两极**：\(u=w=0\)，由 \(d\ne0\) 得 \(H=0\)，这正是上游 W 组。一般取值下 \(x,y\) 不同时为零。
* 其它点：\(D_1=0\) 令 \((x,y)=j(u,w)\)，\(C_1=0\) 迫 \(\widetilde z=jd\)。由 \(\Lambda_t=0\) 得 (2)。一般目标上全是 \(uwd\ne0\) 的普通真逆。确因 (2) 在 \(n\ne0\) 下有三组分量独立定 m，再以 \(2uwj=Hd\) 约束 j、H；若 \(d\) 或 \(uw\) 非零，此行给一个主元。三量中单独有一个为零时多一项限制；若 \(d=uw=0\)，已多两项限制，虽失去最后一行仍至少多一项。使用 §1 的独立量，投影后均非一般靶。

**取向核算。** 省写对七个源坐标取 Jacobian；沿 \(X_0\) 和 \(\Sigma_t\) 称“正”均按先约束后纤维。记
\[
 E_4=2wx-dH,\quad E_5=2(uy-wx),\quad E_6=2(uz-cx).
\]
这是原七行的末三行。在普通零点，\(\Lambda_t=E_4+(1+t)E_5/2,\ D_1=E_5/2\)，有
\[
 C'=C_1+((p+a)u-(q+b)w)D_1,\qquad
 u C'=(u^2+w^2)E_6/2-cwD_1 .
\]
故换三行的行列式为 \((u^2+w^2)/(4u)\)，与旧 \({\cal J}=\det\partial E/(K^{12}u)\) 同号约定。在非两极处，两条余向量为 \((-w,u,0),(-du,-dw,u^2+w^2)\)，叉积是 \((u^2+w^2)n\)，故也与切丛取向一致。两极处 \((\Lambda_t,D_1,C_1)\) 对 \(u,w,H\) 的行列式为 \(d^2(x^2+y^2)>0\)。设
\[
    \omega=-\operatorname{sgn}\det\partial(E_0,E_1,E_2,E_3,u,w,H).
\]
在 \(\Sigma_t\) 上，\(\omega\) 正是 \(\hat n\) 在该极点的局部度：用 \(u,w\) 定极向，隐式消 H 贡献 \(-\operatorname{sgn}d\)，球面极向贡献 \(\operatorname{sgn}d\)。

这也是上游 W 组每点的**原有符号**。将列变为 \(K,\ell,b,a,g,u,w\) 是偶置换，把 H 移过 \(u,w\) 亦然。按该页 §3 取 \(\ell=K\lambda,\ g=K^2G\)，变换行列式正。把前三行化为 \(\nabla_{\lambda,b,a}\Phi\)，第四行消 G 主元 \(2L\) 带负的余子式号，剩余中 K 移到末列再带负号，\(H/K^3=Z_0\)，故
\(\omega=-\operatorname{sgn}(L D_\Phi\,dZ_0/dK)\)。引上游定理：
\[
 W=\sum\omega=-3-n_6-e_0{\bf1}_{h_*>0}\le-2-n_6 .
\]
其中 \(n_6\) 是该页 §1 六次式的不同实根数，\(e_0=\pm1\)，\(h_*\) 是三阶 Hankel 系统余量。W 组的有限性、单性及数值公式均是**引用**。

对截面的任一紧子面 U，其边界无 \((D_1,C_1)\) 零点，则
\[
 \boxed{\quad I_U=W_U+\operatorname{wind}_{\partial U}(D_1+i C_1).\quad}      \tag{5}
\]
这里 \(I_U\) 是 U 内真逆按旧约定的带号和，\(W_U\) 是两极的 \(\omega\) 之和。确因平面映射的边界绕数是内部零点局部度之和，两极的贡献为 \(-\omega\)。于是紧闭分量有
\(I_U=W_U=2\deg(\hat n|_U)\)，还等于 §2 中乘积锚点的符号和。只需**一个**这样的分量带非零度，就不怕其它分量抵消。更一般，U 可有边界，若边上 \(D_1+i C_1\) 避开从 0 起的某整条闭射线且 \(W_U\ne0\)，同样迫出该靶 A 逆。这里使用 W 时可只隔离 U 内的极点，不要求先数全纤维。

## 4　若有共同缺口，端图上必须有定向通路

令 \(s=R_3\)，其余标签固定。用
\(r_* = K^{-2}+K^2+u^2+w^2+\ell^2+g^2+b^2+a^2\)
截断；在 \(K>0\) 的截面上这是 proper 函数。半代数 Sard 给出充分大截面半径之后无临界值，归一化梯度在每个紧带上的流给出各端的圈。有限个两极已全部在截断内。

在外端看 \(D_1=0\)。它与 \(\Lambda_t=0\) 等价于 \(E_4=E_5=0\)，**不随 t 或 s 改变**。外端上 \(uwd\ne0\)：若 \(u=0,w\ne0,d\ne0\)，则 \(x=H=0\)；交换同理。若 \(d=0,uw\ne0\)，则 \(x=y=0\)；若 \(d=0\) 且仅一轴为零，仍另有 x 或 y 为零。每种都给通用三维底至少三个独立限制，故一般固定标签上至多有限。两轴皆零则是 W。余下部分按 x、y 两个主元给光滑曲线，\(D_1\) 在面上横截；再放大截断，每条外逃半支横截每个大圈一次（半代数单调性）。定义
\[
      s^\dagger=s-\frac{C_1}{K^3(u^2+w^2)} .                            \tag{6}
\]
此量不依赖 s，正是将该半支补成 (2) 时的实际第三次标签。每条半支有唯一极限
\(v\in\mathbb R\cup\{-\infty,+\infty\}\)；半支集合和极限均与 t 无关。一般 s 避开有限个实极限值。**不可把所有坐标逃逸都当成 \(s^\dagger\to\pm\infty\)。**

以 \(dD_1\) 后接曲线定向给 \(\Sigma_t\) 定向，一条半支若向外走给 \(\epsilon=+1\)，向内给 \(-1\)。定向也不依赖 t（在 \(D_1=0\) 上加 \(tD_1\) 保持两个约束的外积）。每个端圈 e 按截断边界定向，记相位绕数为 \(b_e(s)\)。则
\[
 b_e(s)=\sum_{e,\ v<s}\epsilon
          =-\sum_{e,\ v>s}\epsilon .                                  \tag{7}
\]
理由是在经过 \(D_1=0\) 时，沿正边界 \(D_1\) 的导数符号是 \(-\epsilon\)。正虚轴的角导数符号正是 \(\epsilon\)，负虚轴则相反。由 (6) 分别对应 \(s^\dagger<s\) 和 \(s^\dagger>s\)。

**端图。** 左结点是各个端圈，右结点是各个极限值 v。同一结点允许重边；每条半支按 \(\epsilon=+1\) 取端到值，\(-1\) 反向。由 (7) 每个左结点平衡。每个**有限**右结点也平衡：在它两侧各取一个足够近的一般 s，由 (5) 求和，
\[
      \sum_e b_e(s)= I_A(s)-W .
\]
引用上游沿第三次项恒定定理，右边不变；由 (7) 差正是这个有限值的全部 \(\epsilon\) 之和。此步不要求把一般点以外的跳跃强行设成零，也没假设连接一对半支的原参数保持有限。

因此若原一般靶无 A 逆，\(I_A=0\)，流入 \(-\infty\) 的净量恰为
\(-W\ge2+n_6\)，从 \(+\infty\) 的净流出同量。有限定向多重图中去掉环、逐次沿流向取路，得到至少 \(-W\) 条**边不重叠**的 \(+\infty\to-\infty\) 路。端圈处要求真的是**同一个连通端**；允许在相同有限极限值处转接其它端，不要求在那里同一正规支。至少一个端圈本身绕数非零，故它经过所有相位，含 \(s^\dagger<s\) 和 \(s^\dagger>s\) 两类。不能删掉中间有限结点后声称某一个端上就有两个无限值。

更强的逐片要求是，在每个连通分量 J 上必须
\[
                 W_J+\sum_{e\subset J}\ \sum_{e,\ v<s}\epsilon=0 .       \tag{8}
\]
对**每种**允许的倾斜都必须如此。一个分量不平衡就否定共同缺口；这不要求其它分量或 B/C 的符号满足任何关系。对所有分量求和又只回到旧总数，**不能从非零 W 单独推出全局覆盖**。

## 5　复验与后续义务

~~~sh
python3 -B verify-tilted-ends.py
PYTHONPATH="$D/synthesis:$D/a_exchange/boundary_chart:$PYTHONPATH" python3 -B verify-tilted-ends.py --cross
~~~
D 为上述固定提交的 MultiplicationBudget/degree32（若 boundary_chart 在外层用其实际位置）。脚本用 python-flint 0.9.0 在 W 有理锚点重算 \(-90221/64\) 主元，从 S、R 的首一运算重建全符号七行，检查八个主元、极点与普通点的换行符号、16 组有理原式、乘积重心及上游交叉。最后几组故意含退化轴，仅查代数恒等式。Euler 数、一般性、截面与端图为经典证明；不声称自动重证了上游的全部极点分类。

仍要在共同一般靶上，证明某种切面不容 (8)，或在它容许时用 B/C 的同靶结构补偿；反例方向则要在公共有限 étale 区同时验证三图真空。这里没有将截面的有限核心当成全部源，也未把 A 的有向数为零当作实际无逆。
