# MF-25　A 图在十六次、五次普通系数平面上的全角度正则覆盖

## 1　结论

取中心化首一实多项式，记 $E=\langle1,X,X^2,X^4\rangle$，
$I=\{3,5,6,\ldots,30\}$，$\omega_i=32-i$。
对任意 $(u,v)\in\mathbb R^2\setminus\{(0,0)\}$，令 $\lambda>0$ 唯一满足

$$
             |u|\lambda^{-16}+|v|\lambda^{-27}=1.
$$

**定理。** 下列每个目标都至少有两个不同的有序正则实 A 原像，且均能用六次非标量乘法实现。

$$
 Y=X^{32}+uX^{16}+vX^5+\sum_{i\in I}\Delta_i X^i\pmod E,
 \qquad |\Delta_i|\le10^{-7}\lambda^{\omega_i}\quad(i\in I).
$$

扰动可在 27 个槽上同时取闭区间内任意值，包括第 16、5 槽。
四个 $E$ 读出任意。特别地，两项的加权量级相同时仍有正则逆。
这里用 [J14 §2](../J14/README.md) 的原 A 图，结论属于真实像。
[J15](../J15/README.md) 的单轴开盒只覆盖这个平面的部分方向。

**平方根坐标推论。** 写 $Y=S^2+R$，其中 $S$ 首一十六次，$S_{15}=0$，
$\deg R\le15$。对任意目标序列和相应正尺度 $\rho$，若
$(2S_0/\rho^{16},R_5/\rho^{27})$ 留在不含原点的紧集内，且
$$
 \frac{S_i}{\rho^{16-i}}\longrightarrow0 \quad(1\le i\le14),
 \qquad
 \frac{R_i}{\rho^{32-i}}\longrightarrow0 \quad(i\in I,\ i<16,\ i\ne5),
$$
则最终都有同样的 A 原像下界。确实，令 $u=2S_0,\ v=R_5$，则
$\lambda/\rho$ 有正下界和有限上界。对 $\rho^{-32}Y(\rho X)$ 展开平方，常数项
$S_0^2/\rho^{32}$ 落在 $E$ 内，其余偏离两项模型的系数全为 $o(1)$。

## 2　两条闭线段和三组初值

对 $\lambda^{-32}Y(\lambda X)$，若 $v<0$ 再反射 $X\mapsto-X$。
在 $I$ 上只需处理
$$
 y(t)=\sigma(1-t)e_{16}+t e_5,\qquad
 t=|v|\lambda^{-27}\in[0,1],\qquad \sigma\in\{-1,1\}.
$$
$e_i$ 是相应的坐标向量。伸缩与反射均由源变量的整数权实现，可逆且保持秩。
在 $u\ne0$ 时取 $\sigma=\operatorname{sgn}(u)$。全程允许 $\|\Delta y\|_\infty\le10^{-7}$。

令 $F$ 为 J14 的 27 个非自由输出，按次数升序取系数。
即 $F=[M^2-N^2+r_{12}T+r_8C]_I$，其中
$$
\begin{aligned}
 C&=X^8+A X^6+B X^5+\chi X^3,\\
 T&=X^{12}+dX^{10}+fX^9+(\chi+Af+Bd-2AB)X^7+t_6X^6+t_5X^5+t_3X^3,\\
 M&=(T+\omega C)(X^4+aX^2+bX)+\alpha T+
           \sum_{0\le i\le8,\ i\ne7}v_iX^i,\\
 N&=qT+jC+n_4X^4+n_2X^2+n_1X .
\end{aligned}
$$
令 $h(k,l)=\chi-Al-Bk+2kl$，守卫依次取
$g=(h(d-A,f-B),h(a,b),q,b)$。前两个非零保证 J14 的第四、五门
三角逆可用。将半差整体换号保持输出且可逆，$q\ne0$ 保证得到另一有序根。
四个自由读出给其余四个方向的单位矩阵块。

下表每行用一组初值，相邻分点给一个闭区间。末两列是 §3 的有理检验结果，
按区间从左至右排列。正边在 $t=1/4$ 更换分支，该点两组守卫均合格，
且符号不同。证明只需每点存在正则逆，无需将各局部逆拼成单值截面。

| $\sigma$ | $64t$ 分点 | 守卫符号 | $1000(D+rH/2)$ 严格上界 | $1000\min_i m_i$ 下界 |
|---|---|---|---|---|
| $-1$ | 0, 16, 64 | $+,+,+,+$ | 61, 73 | 312, 267 |
| $+1$ | 0, 1, 3, 7, 16 | $-,+,+,-$ | 224, 121, 74, 63 | 142, 144, 146, 150 |
| $+1$ | 16, 32, 64 | $+,-,+,-$ | 420, 252 | 273, 287 |

## 3　逐区间的有理证书

区间端点为 $l/64,d/64$，取 $t=(l+d+(d-l)x)/128$，$|x|\le1$。
构造次数至多 14 的源向量 $P(x)$ 和次数至多 7 的近似逆矩阵 $B(x)$。
下文 $B$ 专指这个矩阵。记 $J(x)=F'(P(x))$。
对任意多项式 $U$，以 $\langle U\rangle=\sum_k |[x^k]U|$ 表示逐项绝对值之和，
矩阵和向量按元素计算。令
$$
 A_0=\langle B\rangle,\qquad
 w=A_0\mathbf 1>0,\qquad
 \eta=\|\langle F(P)-y(t)\rangle\|_\infty,\qquad r=2(\eta+10^{-7}).
$$
此处 $w$ 为源范数的权，$\|z\|_w=\max_i |z_i|/w_i$。
为保持低阶抵消，计算
$$
 L=\sum_{k=0}^{7}|[x^k]\, (BJ-I_{27})|
     +\sum_{i=0}^{7}|[x^i]B|\sum_{j>7-i}|[x^j]J|,
 \qquad D=\max_i(Lw)_i/w_i .
$$
故 $\|I_{27}-B(x)J(x)\|_w\le D$，高阶尾项均已计入。

对 $F,g$ 各取非负系数逐单项式支配其绝对系数的多项式 $F^+,g^+$。
取 $U$ 为 $\langle P\rangle+rw$ 逐项向上舍入到 $10^{-24}$ 网格的上界，令
$$
 h=2[s^2]F^+(U+sw),\qquad
 H=\max_i (A_0 h)_i/w_i,\qquad
 m=2|g(P(0))|-\langle g(P)\rangle-r[s]g^+(U+sw).
$$
在以 $P(x)$ 为中心、半径 $r$ 的闭球内，$B(x)F$ 的二阶导数的带权算子范数
至多 $H$。这是逐单项式求二阶偏导后以 $U$ 界住所有坐标、两方向均以 $w$
界住所得。一次导数的相同估计给守卫绝对值逐项下界 $m$。

[核验程序](check.py) 在每个区间验证
$$
                  D+rH/2<0.43,\qquad \min_i m_i>0.14.
$$
固定 $x$ 和扰动，令 $\Phi(z)=z-B(x)(F(z)-y(t)-\Delta y)$。
中心移动的带权范数至多 $r/2$，因为 $|B(x)|\mathbf 1\le w$。
从中心作一次 Taylor 展开，球内像点距中心至多
$r/2+Dr+Hr^2/2<0.93r$。整个闭球上 $\|\Phi'\|_w\le D+rH<0.86$。
因此 $\Phi$ 有不动点，且 $B(x)F'(z)$ 在球内可逆。
两个方阵因子均可逆，故不动点给所需的正则真根。

## 4　复算

程序仅依赖 Python 3.11+ 和 python-flint 0.9.0，须保持断言。
三组初值按 J14 顺序，分母 $10^4$。每行从首区间开始，
后续区间只借前一区间的有理中心作初值。每个中心作八步网格 Newton，
再逐阶抵消残差和逆矩阵误差，得到 $P,B$ 的候选系数。
两者的系数公共分母取 $W=10^{24}$，程序中输出、导数和守卫分别乘
$W^6,W^5,W^2$。最终判据只用重新代入后的完整多项式，不依赖迭代收敛。
程序符号核对 1544 个单项式、729 个偏导、权、末门对称及所用支配式。

~~~sh
python -B check.py
PYTHONPATH="$D/synthesis:$D/a_exchange/boundary_chart:$PYTHONPATH" python -B check.py --cross
~~~

第二条另需 SymPy 和[固定提交](https://github.com/nuodeng33/open-math-lean-studies/tree/ebd7f53001554bc0566b20fc881f3adabeaf2797/MultiplicationBudget/degree32)
下的 `MultiplicationBudget/degree32` 目录作为 `D`。它用原 `a_orientation.ordered`
在八个有理中心比对输出和全部 216 条导数列。单变量次数至多六，故对称差分
步长 $1,2,3$ 及权 $(45,-9,1)/60$ 精确。两种复算均通过。
这是经典证明加有理算术证书，尚未作端到端 Lean 形式化。
