# U06：独立三射线的统一小违例上限

**范围。** $2<p<3$，仅针对 [U04](U04-three-column-curvature.md)、[U05](U05-cross-gap.md) 所述三个标量列外积线性无关的全局极大值。这里只给解析上限，不把接近一当成不大于一。经典证明，未 Lean。

令 $\alpha=1/\kappa=(p-2)/2\in(0,1/2)$，
$$
A_\alpha=\frac{(1-\alpha)(1-2\alpha)}{1+\alpha},\qquad
B_\alpha=\frac{(1-\alpha)(2-\alpha)}{\alpha(1+\alpha)} .
$$
若 $\gamma>1$，则
$$
1-\gamma^{-1}<\frac{A_\alpha}{91},
\qquad
\frac{\|T\|_p}{\|C_p(T)\|_p}=\sqrt\gamma
<\left(1-\frac{A_\alpha}{91}\right)^{-1/2}
<\sqrt{\frac{91}{90}}.
\tag{1}
$$

## 1. 消去谱比

记 $E_\kappa(r)$ 为 U05 (3) 右端。置 $r=e^{-2\alpha y},\ y>0$。由 U04 §5 的恒等式，
$$
E_\kappa(r)=\frac{
A_\alpha(\cosh(2y)-1)+B_\alpha(\cosh(2\alpha y)-1)
-(\cosh(2(1-\alpha)y)-1)}
{8\sinh(\alpha y)\sinh^3 y\cosh((1+\alpha)y)}.
\tag{2}
$$
具体地，U05 (3) 中 $G_\kappa$ 前的因子为 $\sinh(\alpha y)/(\sinh y\cosh((1+\alpha)y))$，U04 §5 中 $(b-2a)/b=A_\alpha,\ (b+2)/b=B_\alpha$。由此得到 (2)。

分子中 $(2y)^{2j}/(2j)!$ 的系数为
$$
c_j=A_\alpha+B_\alpha\alpha^{2j}-(1-\alpha)^{2j}\qquad(j\ge1).
$$
直接代入得 $c_1=c_2=0$。对 $j\ge3$ 令 $d=2j-4$，利用 $c_2=0$ 得
$$
\begin{aligned}
c_j
&=A_\alpha[1-(1-\alpha)^d]
+B_\alpha\alpha^4[\alpha^d-(1-\alpha)^d]\\
&< A_\alpha\,d\alpha .
\end{aligned}
$$
最后一步用 $0<\alpha<1/2$ 和 $1-(1-\alpha)^d\le d\alpha$。分母严格大于 $8\alpha y\sinh^3 y\cosh y$。由 U04 知原分子正，故
$$
E_\kappa(r)< A_\alpha
\frac{\sum_{j\ge3}(2j-4)(2y)^{2j}/(2j)!}{8y\sinh^3 y\cosh y}.
\tag{3}
$$

## 2. 仅用有理数的余项界

令 $z=(2y)^2$。因 $8y\sinh^3 y\cosh y=y(\sinh(4y)-2\sinh(2y))$，(3) 中分母减去分子级数的 $91$ 倍等于
$$
\sum_{j\ge2}
\big[j(2^{2j-1}-2)-91(2j-4)\big]\frac{z^j}{(2j)!}.
$$
$j\ge7$ 时括号严格正（已有 $2^{2j-1}-2>182$），前五项等于 $z^2 P(z)$，其中
$$
P(z)=\frac12-\frac{23}{180}z+\frac{z^2}{288}
+\frac{167}{302400}z^3+\frac{2887}{119750400}z^4 .
$$
在 $z\ge0$，$P(z)-z^2/288$ 凸，故
$$
P(z)\ge\frac{39}{4400}-\frac{521}{92400}(z-6)+\frac{(z-6)^2}{288}>0.
$$
最后一个二次式首项系数正且负判别式为 $779609/8537760000>0$。这证明 (3) 中的比值小于 $1/91$。代回 U05 (3) 即得 (1)。

## 3. 正确的全局量词

在给定输出维度上限、列数和列宽任意时，记最优原矩阵比值为 $M_p$，相同输出上限、至多两列的最优比值为 $M_{p,2}$。由 G04 至多三列归约，若三列标量外积相关则可消去一列。因此
$$
M_p\le\max\left\{M_{p,2},\left(1-A_\alpha/91\right)^{-1/2}\right\}.
$$
等价地，若某输入的比值超过第二项，必存在同输出上限、至多两列的违例，且比值至少同样大。不知道 $M_{p,2}$ 时不能把第二项单独写成一般上界；也没有排除三列的微小严格违例。

