# 常数纤维的 g 极点有向总和及 247 个复中心

固定 [CONSTANT-POLES](CONSTANT-POLES.md) 的一般 26 项，仍用该页五行
\(\mathcal C\) 及其行列式 \(J_c\)，列序为 \((a,b,L,K,\alpha)\)。
写 \(j=z-3xy/4,\ H=-4j/3,\ p=x-4a,\ \beta=y-4b,\ T=j+3p\beta/4\)。
只在 \(K>0\) 的实中心求和，每个中心按正 q 计一次。
令 \(G_0,G_1,J_*,J_{\rm cut},n\) 为
[固定上游的倒数 g 边界公式](https://github.com/nuodeng33/open-math-lean-studies/blob/ebd7f53001554bc0566b20fc881f3adabeaf2797/MultiplicationBudget/degree32/synthesis/a-g-boundary.md)
的量。上游让第三余式趋于无穷，这里第三余式固定，改变平方根常数。

**定理。** 五行系统在 \(K\ne0\) 的一般复纤维恰有 247 个简单点。
两个实和为
\[
 \boxed{\begin{aligned}
  \sum\operatorname{sgn}(T J_c)&=1-G_0=-1-J_*-J_{\rm cut},\\
  \sum\operatorname{sgn} J_c&=\operatorname{sgn}j-G_1
                                  =\tfrac n2\operatorname{sgn}j .
 \end{aligned}}                                                       \tag{1}
\]
因此 [CONSTANT-POLES §5](CONSTANT-POLES.md) 中若取到全部 g 极点，
带 k 符号的交数修正项只需六次、九次和二次计算。
例如[旧有向数为零的一组资料](https://github.com/nuodeng33/open-math-lean-studies/blob/ebd7f53001554bc0566b20fc881f3adabeaf2797/MultiplicationBudget/degree32/synthesis/a-index-zero.md)
第一行的邻域中，一般标签上 \(n=4,j<0,J_*=-1,J_{\rm cut}=-4\)，
两和分别是 4 和 \(-2\)。本页只处理 g 极点修正，不计常数纤维的其它端。

## 1. 同一条三式曲线与不同的第四行

在 [FOURTEEN §2](FOURTEEN.md) 取 \(U=W=G=0\)，
前四行记作 \(E_0,E_1,E_2,E_3\)，保留 \(B_i=R_i/K\)。
这里 \(E_3\) 已减去 \(2bE_1+2aE_2\)。
与上游变量的对应为
\[
 \lambda=\ell/K=L,\qquad F_0/K^2=E_0,\qquad F_i/K^3=E_i\quad(1\le i\le3).
\]
这些 K 幂来自[未伸缩的七行](https://github.com/nuodeng33/open-math-lean-studies/blob/ebd7f53001554bc0566b20fc881f3adabeaf2797/MultiplicationBudget/degree32/synthesis/a-shift-high.md)
中的 \(r=K^3(Y-M^2)+(KF+Q)^2\) 对应 FOURTEEN 的 \(K^4 C\)。
写
\[
 \begin{gathered}
 e=X^4+aX^2+bX,\quad \mathfrak B=\operatorname{res}S/e^2,\quad
 \mathfrak M=\operatorname{res}S/e,\quad \mathfrak A=\operatorname{res}(eR/S),\\
 D_0=2TL-\mathfrak B-\tau/K,\qquad
 F=T(L^2-K/4)-\mathfrak M+\mathfrak A/K,\qquad
 C=\beta E_1-pE_2,\qquad Y_g=E_3.
 \end{gathered}
\]
\(\operatorname{res}\) 取无穷远负一次系数。上游三式曲线是
\(\Gamma=\{F=D_0=C=0,\ K\ne0\}\)。
其定向由第四行 f 给出
\[
            J_4(f)=\det\partial_{K,L,b,a}(F,D_0,C,f) .
\]
在 \(Y_g=0\) 上，它与旧 \(J_4\) 同号。确实 \(\ell=KL\) 及诸行的 K
幂在正 K 下保号，\(F=E_0+L D_0\)，上游的第二行乘正因子得到 \(D_0\)。

把 CONSTANT-POLES 的 \((\Lambda^0,(S^\circ_3-S_3)^0,D_2^0,D_1^0,P_7^0)\)
记为 \((\Lambda,E,A,B,P)\)。直接恒等式为
\[
 D_0=-2\Lambda,\quad F=E+LD_0,\quad E_0=E,\quad E_1=A,\qquad
 E_2\equiv B,\quad E_3\equiv P+\beta A+pB\pmod{(E,\Lambda)}.           \tag{2}
\]
[核验器](pole_sum.py) 用 \(B_{11},B_{15}\) 的单位主元验证末两式。
在 \(\Gamma\) 上改用第四行
\[
              Y_c=E_3-T E_1/p=E_3-T E_2/\beta .                    \tag{3}
\]
在 p 或 \(\beta\) 非零处至少一式可用。
一般中心有 \(p\beta\ne0\)，由 (2) 可用 \(\alpha=-A/(2p)\) 反解。
事实上五行依次为
\[
      \Lambda,\ E,\ A+2p\alpha,\ B+2\beta\alpha,\ P+2(T-2p\beta)\alpha .
\]
在第三行以外消去 \(\alpha\) 后，第四行变为 \(-C/p\)，第五行变为
\(P+\beta A+pB-TA/p\)，均按前两行消元。由此在零点精确有
\[
 \begin{aligned}
 J_c&=-2\det\partial_{a,b,L,K}(\Lambda,E,C,Y_c)\\
    &=-\det\partial_{K,L,b,a}(F,D_0,C,Y_c)=-J_4(Y_c).
 \end{aligned}                                                       \tag{4}
\]
第一步第三行第五列的余子式为正，主元 \(2p\) 与 \(-1/p\) 相乘。
第二步把 \((\Lambda,E)\) 换成 \((F,D_0)\) 行列式为 2，
四列倒序为偶排列。求 K 导数始终保持 R 固定。
这个负号和下面新增的仿射极点均影响总和。

## 2. 新增的三处仿射极点

按上游 §2，一般参数下 \(\Gamma\) 光滑。\(T=0\) 时
\(p\beta=H\ne0\)，新旧第四行相等，故所有 T 越零的修正 \(J_{\rm cut}\)
都不变。p 或 \(\beta\) 单独消失时 (3) 的另一式正则。
在 \(p=\beta=0\) 有 \(T=j\ne0\)，先用 \(D_0=0\) 解
\(L=(\mathfrak B+\tau/K)/(2T)\)。余下 \(4TF=0\) 写成
\[
       f(K)=(\mathfrak B+\tau/K)^2-KT^2-4T\mathfrak M+4T\mathfrak A/K=0.
\]
此处旗已定。\(K^2f\) 为三次式，常数 \(\tau^2\)，首项 \(-T^2\)。
一般三根简单，例如 \(\mathfrak A\) 中的 \(R_{11}\) 可以单独变动，
在 \(K\ne0\) 上只需避开一个非常数有理函数的有限临界值。
一般 \(R_{10}\) 又保证这些根上 \(E_1\ne0\)。
此处 C 对 \((b,a)\) 的微分是 \((-4E_1,4E_2)\)。
按 §1 的行列式顺序，
\[
      J_4(p)=\frac{f'(K)}{4T}\,2T\cdot16E_1=8E_1 f'(K)\ne0 .
\]
所以 p 是局部参数，三点均为 \(Y_c\) 的一阶极点，
其首项为 \(-T E_1/p\)。它们不是五行交点。

在实正 K 部分，记 \(\sigma_p=\operatorname{sgn}J_4(p)\)。
对一条实侧，上游的端点贡献是
\(-\operatorname{sgn}(p)\sigma_p\operatorname{sgn}(\text{被计函数})/2\)。
两侧合计，对 \(TY_c\) 给 \(\operatorname{sgn} f'(K)\)，
对 \(Y_c\) 给 \(\operatorname{sgn}(j f'(K))\)。
f 在零端为正，在正无穷端为负，全部正根的导数符号和为 \(-1\)。
故两项总改变量分别为 \(-1,-\operatorname{sgn}j\)。

## 3. 旧无穷端的全部阶和实号都保留

这里沿用上游 §§4–6 的曲线正规化端点分类和局部主元，只需重算第四行。
当 a、b 有限时，所有这些端都有 \(|L|\to\infty,\ T\to0,\ p\beta\to H\ne0\)，
K 有非零有限极限，或 \(K/L^2\to\pm4\)。
由 \(E_1\) 的支集知 \(E_1=O(L^3)\)，而旧第四行
\(Y_g\sim 2H L^3(1+3K/(4L^2))\)，所以 \(Y_c/Y_g\to1\)。

对发散形状使用上游的物理量，暂以 \(a,b\) 表示乘过
\(\rho^2,\rho^3\) 的值，写
\[
          l=\rho^4 L,\qquad k=\rho^8K,\qquad r=\rho^9\tau/K .
\]
\(E_1,T,p,Y_g,Y_c\) 分别乘 \(\rho^{14},\rho^5,\rho^2,\rho^{17},\rho^{17}\)。
以下表中所有首项都已作此变换，不在极限中遗漏 \(T/p\) 的权。
同尺度和二次主导取 \(a=e=\pm1\)，用相应 l 方程取余。
计算复端时取 \(e=1\) 已足够。

**同尺度。** 两行均列 \(Y/(eb)\) 的首项。

| 中心与 l 方程 | 旧 \(Y_g\) | 新 \(Y_c\) |
|---|---|---|
| \(r=0,\ 216l^3-588l^2+558l-193=0\) | \(544(3l^2+9l-11)/27\) | \(340(3l^2+9l-11)/27\) |
| \(k=0,\ 324l^4-300l^3-884l^2+750l-39=0\) | \(2(15720l^3-32576l^2+12270l+2373)/135\) | \((20640l^3-42274l^2+15900l+2937)/135\) |

**二次主导。** 取 \(b=\rho^3 y v,\ r=\rho^3 y R\)，
两行均列 \(Y/(e\rho^3 y)\) 的首项。按物理权，原目标低于最高次的
系数中，二次降阶的 x 不能单独给出奇权项，故两行均只需保留
\(b,r,\rho^3 y\) 的一次项。

| 中心与 l 方程 | 旧 \(Y_g\) | 新 \(Y_c\) |
|---|---|---|
| \(R=0,\ 216l^3-348l^2+198l-37=0\) | \((84l^2-84l+23)/9\) | \(5(84l^2-84l+23)/72\) |
| \(k=0,\ 36l^4-60l^3+20l^2+6l-3=0\) | \(-(198l^3-288l^2+123l-13)/24\) | \(-(144l^3-198l^2+78l-7)/24\) |

四行中新旧分子与对应方程都互素。按 l 实根递增顺序，两列符号均依次为
\((+),(-,+,-,+),(+),(+,-)\)。脚本用有理隔离区间和 Sturm 计数核验。

**一次主导。** 取 \(b=1,\ a\sim3l^2/2,\ \rho\asymp l^4,\ r\to4\)。
有 \(T\sim18l^2,\ p\sim-6l^2,\ E_1\sim3l^2/2,\ Y_g\sim-8l^2\)，
故 \(Y_c\sim-7l^2/2\)。因此此处也既不变阶，又不变实号。

## 4. 合计

在同一条曲线上数 \(TY_c,Y_c\) 的越零方向。
第一个和仍扣掉上游的 T 越零修正，§2 加入的两个端点和之外，
全部端点与修正均由 §3 保持。
所以 \(J_4(Y_c)\) 的两项符号和为 \(G_0-1,G_1-\operatorname{sgn}j\)。
再乘 (4) 的负号，用上游 \(2G_1=(n-2)\operatorname{sgn}H\)
及 \(G_0=2+J_*+J_{\rm cut}\)，即得 (1)。

复次数按上游计 \(-K Y_c|_{R_7=0}\) 的极阶总和，
因为 \(Y_c\) 对 \(R_7\) 的斜率是 \(1/K\)，曲线本身不读 \(R_7\)。
原 244 个极阶全部保持，又添 §2 的三个一阶极点。
在每个非常数分量上取一般水平即可。常数分量若有则给一般水平零贡献。
\(p=0\) 或 \(\beta=0\) 的非公共零点都可用 (3) 延拓，
一般水平避开这些点，因为 \(\Gamma\) 上对应的仿射截口有限，
例如 \(p=0,\beta\ne0\) 时用 \(D_0,F,E_1\) 三个独立标签主元即可。
于是全部 247 个交点均能由 (2)–(4) 双向恢复，且一般水平只有简单点。

## 5. 在正 K 轴内截断

也可只计 \(K>k_0\) 的中心，其中 \(k_0>0\) 是一般截值。
用 [MORSE-A §5](../MORSE-A-15/README.md) 的 60 点截面
\(\Gamma\cap\{K=k_0\}\)，只取实点。
令 \(J_3=\det\partial_{L,b,a}(F,D_0,C)\)，在截面上置
\(d=\operatorname{sgn}Y_c-\operatorname{sgn}Y_g\)。
取 \(k_0\) 避开 f 的根、两种第四行的零点及极点和 T 越零点的 K 值。
沿用该页的 \(G_i^>(k_0)\)，直接有
\[
\begin{aligned}
 \sum_{K>k_0}\operatorname{sgn}(TJ_c)
   &=-G_0^>(k_0)-\tfrac12\sum_{\rm 截面}d\,\operatorname{sgn}(T J_3)
                      +\mathbf1_{f(k_0)>0},\\
 \sum_{K>k_0}\operatorname{sgn} J_c
   &=-G_1^>(k_0)-\tfrac12\sum_{\rm 截面}d\,\operatorname{sgn} J_3
                      +\operatorname{sgn}j\,\mathbf1_{f(k_0)>0}.
\end{aligned}
\]
确实在截口用局部参数 \(K-k_0>0\)，其方向是
\(-\operatorname{sgn}J_3\)。§2 的 f 在此半轴上的导数符号和
为 \((-1-\operatorname{sgn}f(k_0))/2\)，其余改动与 §4 相同。
两截值之间取差即可。这两个公式都无需把截面上的实根连续编号。

**复算。** 本目录运行 `python -B pole_sum.py`，
需要 python-flint 和 SymPy。程序从 [fourteen.py](fourteen.py) 与
[constant_poles.py](constant_poles.py) 复算 (2)，按三个实际中心核对
(4) 的两种行列式，包括 \(B_i=R_i/K\) 的 K 导数。
又验 §2 的主元和 §3 的四组余式、实根处符号及一次主导的首项。
原曲线无穷端穷尽与定向沿用开头链接的固定上游论证。本页未新增 Lean。
