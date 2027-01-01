# 同一张椭圆曲线的自积上，参数停留阶数给出严格的逐级分离

**工作手证，待独审。** 本页使用 [XVII](./silent-XVII.zh.md)、[XVIII](./silent-XVIII.zh.md) 的单支有理参数及主册 W1380 的绝对微分核。固定
$$
 k=\overline{\mathbb Q},\quad t\in\mathbb C\setminus k,\quad
 K=k(t),\quad K'=\overline K\cap\mathbb C,\qquad
 E:\ y^2=x(x-1)(x-t),\qquad X=E^{2p},\quad p\ge1 .
$$
$K'$ 指 $\mathbb C$ 中所有对 $K$ 代数的元素。对 $\ell=1,\ldots,p+1$，在 XVII 取
$$
       b=p,\quad w=2p,\quad a=p-\ell+1,\quad i=0 .
$$
于是每次都只用一张单支有理曲线 $C_\ell/k$，无需其他乘子。记 $\mathcal R_\ell$ 为其整 $K_0$ 读数的实际像，置于 $H^{2p}/F^{p+1}$ 中。下文 $H^j$ 是复数底 de Rham 上同调。将 $H^{p,p}$ 视为 $F^p/F^{p+1}$。

## 一　各分量的次数

记 $V=H^1(E)$，对 $0\le q\le p$ 令
$$
               T_q=\operatorname{Sym}^{2q}V\otimes(\det V)^{p-q}.
$$
用 Künneth、杯积 $\det V=H^2(E)$ 以及二元张量的分解，取
$$
           H^{2p}(X)=\bigoplus_{q=0}^p T_q^{\oplus m_q},\qquad
           m_q=\binom{2p}{p-q}^{\!2}-\binom{2p}{p-q-1}^{\!2}.
                                                            \tag{1}
$$
越界二项式为零。确实 $\operatorname{Sym}^j V\otimes V$ 向 $\operatorname{Sym}^{j+1}V$ 的乘法有平均截面，核由两槽交错给出的 $\operatorname{Sym}^{j-1}V\otimes\det V$ 充满。重复即得上式的形状。每步定义在 $K$ 上，保滤过且与高斯–马宁联络相容。$T_q$ 的非零分次恰在 $p-q,\ldots,p+q$，各一维。比较 $(p-q,p+q)$ 型的重数 $\binom{2p}{p-q}^2$ 后相减，得 (1)。

下式中 $(T_q)^{p,p}$ 表示 $\operatorname{gr}^p_F T_q$。有
$$
 \boxed{\ \mathcal R_\ell\cap H^{p,p}= (T_0)^{\oplus m_0},\qquad
  \langle\mathcal R_\ell\rangle_{\mathbb C}\cap H^{p,p}
           =\bigoplus_{0\le q<\ell}((T_q)^{p,p})^{\oplus m_q} .\ } \tag{2}
$$
所以先取复张成，再与纯型相交，给出从 $\binom{2p}{p}^2-\binom{2p}{p-1}^2$ 到 $\binom{2p}{p}^2$ 的严格 $p$ 次增加。同一张 $X$ 上所有参数数值均固定。只调整要停在哪个形式阶数的曲线及读出泛函。这里的“停”只指所指定的余类位于 $M_\ell\setminus M_{\ell+1}$，不要求曲线上其他余类也停在该层。

## 二　直接计算一阶系数

取 $D=d/dt$。光滑仿射开部上避掉无穷点与 $x=t$，令 $Dx=0,\ Dy=-y/(2(x-t))$。用这个提升对相对形式求导，得到高斯–马宁作用。写 $\omega=dx/y$，则
$$
  \nabla_D\omega=\frac{\omega}{2(x-t)}
          \equiv\frac{(x-t)\omega}{2t(t-1)} .
$$
因为 $d(y/(x-t))=((x-t)-t(t-1)/(x-t))\omega/2$。该计算也检出完整曲线上的非零 Higgs 箭头。若右边与某个正则形式成比例模恰当形式，则 $x\omega$ 减一常数倍的 $\omega$ 为有理函数的微分。它恰在无穷点有二阶极点，相应有理函数须仅在此有一阶极点，与属一矛盾。

因此在 $T_q$ 上，各相邻分次向下降一步的系数都非零。具体取适配 $F$ 的 $K$ 基 $e_j$，$0\le j\le2q$，$e_j$ 的形式级为 $p-q+j$，在对称幂中用 $j$ 枚 $\omega$，其余用任一补向量，外乘行列式基。写
$$
           \nabla_D e_j=\sum_{i\ge j-1}A_{ij}e_i .
$$
则 $A_{j-1,j}\ne0$，由上一计算乘 $j$ 得到，行列式项没有向下贡献。

## 三　求出整个读数而非仅判消失

按 XVII 与 W1380，$\mathcal R_\ell$ 是 $F^a H^{2p}/F^{p+1}$ 中在 $\Omega^1_{\mathbb C/k}\otimes (F^{a-1}/F^p)$ 里导数为零的向量。可以在 (1) 各份分别计算。$q=0$ 时该份可取任意复系数。$q\ge\ell$ 时，若有非零向量，其最小非零指数 $j$ 至少一。导数在 $j-1$ 槽的分量就是其首系数乘 $A_{j-1,j}\,dt$，矛盾。

余下 $1\le q<\ell$。写 $x=\sum_{j=0}^q x_je_j$。消失条件恰为
$$
       dx_i+\left(\sum_{j=0}^{i+1}A_{ij}x_j\right)dt=0,
                            \qquad 0\le i<q .
$$
先模掉 $dt$，得 $x_0\in K'$。这是因为在特征零下，超越元可扩为超越基，在 $\Omega^1_{\mathbb C/K}$ 中微分非零。$K'$ 上 $D$ 唯一延拓，且 $df=(Df)\,dt$。现在用
$$
  x_0=f,\qquad
  x_{i+1}=-(D x_i+\sum_{j=0}^i A_{ij}x_j)/A_{i,i+1}                \tag{3}
$$
逐次唯一求出全部坐标。反向每个 $f\in K'$ 都给一份实际读数。公式 (3) 说明，坐标正是函数列 $f,Df,\ldots,D^qf$ 经一张 $K$ 上可逆下三角矩阵变换后的结果。

单份读数要纯型就必须 $f=0$，从而该块全零。取复张成时选 $f=1,t,\ldots,t^q$，导数矩阵上三角且对角依次为阶乘。于是张满整份 $T_q/F^{p+1}$，特别给出其中的 $(p,p)$ 线。由此证完 (2)。

本例不能用于推翻有理霍奇猜想。额外部分是复方向。按 [Abdulali，定理 6.1 证明首段](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/E29EBF5DD980BF5D35FD2840CFC8818B/S0010437X9700064Xa.pdf/div-class-title-abelian-varieties-and-the-general-hodge-conjecture-div.pdf#page=13)，椭圆曲线积的有理霍奇类由除子生成。以绝对 $d\log$ 作杯乘，每个这样的类都在 $\mathcal R_1$ 的复张成内。所以 (2) 中其余新方向没有额外有理霍奇类。下页在每一层精确计算纯型目标需要多少枚整类才能线性合成。
