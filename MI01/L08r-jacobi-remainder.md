# L08r：把负预算分摊的谱比平均移到同一条 Jacobi 测度上

**边界。** 本文给 [L13k](L13k-scalar-budget.md) (5) 一个精确等价表示，并把一种足够的切线比较化为显式秩一余差。由此看出为什么不能要求余差在全 Hilbert 空间为负半定。给定的特殊向量及相应中心不等式仍须证明；这里不据此声称 [L13k](L13k-scalar-budget.md) 的中间紧区、[L13j](L13j-moving-projection-target.md) 的分摊或原题已经解决。以下是经典推导，未 Lean，未主张首创。

## 1. 同一个乘法算子

采用 L13k 的记号：实 $K\ge8,\ t=K+1,\ \theta=1/t,\ G_t(x)=(1-x^t)/(1-x)$；
$0<\lambda_j=z_j/(1+z_j)<1,\ H=\sum\pi_j G_t(\lambda_j),\ b_j=G_t(\lambda_j)/H$，
$a,\sigma,m,C,E,Z$ 均同该稿 §1。以下计算只要 $t>1$ 且所用的正分母成立。对任意谱比 $X>0$，置
$$
 u=1/X,\qquad
 A=\frac{C+KE+t\sigma m u-(C-E)u^t}{t},\qquad
 P=\frac{t}{G_t(u)} .
$$
由 L13k (4)，$1-tA/H=W/X^t>0$；等价地，$tA<H$。注意 $A$ 可为负。以下的向量和算子不依赖原矩阵的维数。

在 $(0,t)$ 上取概率测度
$$
 d\nu(s)=\frac{\sin(\pi\theta)}{\pi}
                \left(\frac{t-s}{s}\right)^\theta ds.
$$
在 $L^2(\nu)$ 上令 $S$ 为乘 $s$ 的算子，$e(s)=1$。写
$$
 R_\rho=(I+\rho S)^{-1},\quad
 p(\rho)=\langle e,R_\rho e\rangle
         =\frac{(1+t\rho)^\theta-1}{\rho},\qquad \rho>-1/t, \tag{1}
$$
零点用连续值 $1$。事实上取 $s=t/(1+x)$，对 $1+t\rho$ 与 $1$ 作
$y^\theta=(\sin\pi\theta/\pi)\int_0^\infty y x^{\theta-1}/(y+x)\,dx$
的差商并乘 $t$ 即得 (1)；也证明归一化。于是
$$
 g(\rho,\zeta):=\langle R_\rho e,R_\zeta e\rangle
       =\frac{(1+t\rho)^\theta-(1+t\zeta)^\theta}{\rho-\zeta}
$$
由 $\rho R_\rho-\zeta R_\zeta=(\rho-\zeta)R_\rho R_\zeta$ 得到，仍按导数取同点值。

置 $f_y=R_{(y^t-1)/t}e$，则 $\langle e,f_u\rangle=P$。
对 $0<\lambda<1$ 令
$$
 V_\lambda=ee^*+(1-\lambda)S,\qquad
 h=Ae-mf_u.
$$
有
$$
 \|V_\lambda\|=\frac t{G_t(\lambda)},\qquad
 I-A b_j V_{\lambda_j}\succ0 .
 \tag{2}
$$
确实 $k=G_t(\lambda)/t,\ d=1-\lambda$ 满足 $t k d=1-\lambda^t<1$。在正定算子 $I-kdS$ 上扣去 $k ee^*$，恰因 $k p(-kd)=1$ 而半正定并有非零核。这给出范数等式和第二条，负 $A$ 时后者自动成立。

## 2. 单列公式与均值

对 L13k (5) 中的 $F_j$，有
$$
 \boxed{\quad X F_j(X)=1+b_j(A-2mP)+
        b_j^2\left\langle h,V_{\lambda_j}
                        (I-A b_jV_{\lambda_j})^{-1}h\right\rangle .\quad}
 \tag{3}
$$
最重要的是 $h$ 只由 $t,a,\sigma,X$ 决定，连 $H$ 也不进入这个向量。各列只改变正算子中的一个实参数和 $b_j$。

**证明。** 省去下标，记 $\lambda=\lambda_j,\ d=1-\lambda,\ b'=b_j,\ \rho=-d A b',\ \zeta=(u^t-1)/t$。由 L13k (4)，$\widetilde Y/X^t=1+t\rho$，故 $\widetilde d/X=( (1+t\rho)^\theta-\lambda)/d=1-A b'p(\rho)$。
按该稿 (5) 有
$$
 \tau c(\widetilde Y)=m b'g(\rho,\zeta),\qquad
 \frac{X\tau^2}{(1+z_j)P_0(\widetilde Y)}
 =m^2 b'^2 d\,\frac{g(\zeta,\zeta)-g(\rho,\zeta)}{\rho-\zeta}
 =m^2 b'^2 d\,\langle f_u,S R_\rho f_u\rangle .
$$
这里 $\tau=m b'X^K,\ g(\zeta,\zeta)=u^{-K}$，用了 $1/P_0(y)=t(1-c(y))/(y-1)$；重合点由连续性成立。因此 $X F_j$ 恰为
$$
 \frac{(1-m b' g(\rho,\zeta))^2}{1-A b'p(\rho)}
           +m^2 b'^2 d\,\langle f_u,S R_\rho f_u\rangle .
$$
另一方面，秩一求逆给
$$
 V_\lambda (I-A b'V_\lambda)^{-1}
 =d S R_\rho+\frac{R_\rho ee^* R_\rho}{1-A b'p(\rho)} .
$$
代入 (3)，用 $A b'd S R_\rho=R_\rho-I$，含 $A$ 和 $m$ 的项合并后恰得上式。证毕。

写
$$
 \mathcal Q(b,V)=b^2 V(I-A b V)^{-1}.
$$
由 $\sum\pi_j b_j=1$，L13k (6) 等价于
$$
 \sum_j\pi_j\langle h,\mathcal Q(b_j,V_{\lambda_j})h\rangle
 \ \le\ \frac{XG_K(aX)}g-1-A+2mP-c_* X(1+X)^{K-1}\Delta^2 .\tag{4}
$$
这是原来的同一组 $b_j$，没有变更列预算。两个端部已有 L13k 处理，因而乘 $X$ 不改变中间紧区的严格余量要求。

## 3. 一个足够的切线与精确秩一余项

取 $\beta=Z/(1+Z+\epsilon)$，于是 $\sum\pi_j/\lambda_j\le1/\beta,\ b_0=G_t(\beta)/H\le1$。记
$$
 M=A b_0,\quad V_0=V_\beta,\quad
 x=(I-M V_0)^{-1}h,\qquad
 F(y,V)=y^2 V(I-M y V)^{-1}.
$$
$\mathcal Q(b_j,V_{\lambda_j})=b_0^2 F(G_t(\lambda_j)/G_t(\beta),V_{\lambda_j})$。
若对全部所需 $\lambda=\lambda_j$，写 $y=G_t(\lambda)/G_t(\beta)$，有
$$
 \left\langle h,\{F(y,V_\lambda)-F(1,V_0)
                 -(y-1)\partial_y F(1,V_0)\}h\right\rangle
 \ \le\ \beta^2(1/\lambda-1/\beta)\langle x,Sx\rangle ,
 \tag{5}
$$
则 (4) 左侧不超过 $\langle h,\mathcal Q(1,V_0)h\rangle$。这是先求均值，再用 $\mathcal Q(b,V_0)$ 关于 $b$ 的凸性：谱值 $v\ge0$ 上的二阶导数为 $2v/(1-A b v)^3$。区间 $[b_0,1]$ 的分母为正，因为 L13k (2) 及 $\epsilon$ 充分小给 $tA<G_t(\beta)$（用 L13k (4) 但把 $H$ 换成 $G_t(\beta)$）。由此除 (5) 外还需核对中心右界，不能只凭 (5) 声称 (4)。

下给 (5) 的**等价**代数式。设 $\lambda\ne\beta$（相等时 (5) 直接等号），记
$$
 L=\frac{y-1}{\lambda-\beta},\qquad
 \varphi=1-(1-\lambda)L=\frac{[\lambda,\beta]v^t}{G_t(\beta)},\qquad
 \alpha=M y,\qquad r=(1-t\alpha(1-\lambda))^{1/t}.
$$
则 (5) 等价于
$$
 \boxed{\quad
 \lambda\left|\int (1-\varphi f_r)x\,d\nu\right|^2
      \le (r-\lambda)\int s(1-\lambda\varphi^2 f_r)|x|^2\,d\nu .\quad}
 \tag{6}
$$
其中 $x$ 有显式表达：令 $p_*=(1-tM(1-\beta))^{1/t}$，则
$$
 x=f_{p_*}\left[
   \frac{1-\beta}{p_*-\beta}\left(A-mM\,\frac{t}{[p_*,u]v^t}\right)-m f_u
                \right].
 \tag{7}
$$
这里 $[p_*,u]v^t$ 是函数 $v\mapsto v^t$ 的差商。式 (7) 由 (1) 及秩一求逆立即得到，且不以 $A$ 作除数。

为证 (6)，用 $D=LV_\lambda-S$，有 $y V_\lambda-V_0=(\lambda-\beta)D$。把 (5) 左减右并除 $(\lambda-\beta)^2$，用两次 resolvent 身份，得到
$$
 \left\langle x,\left[L^2 V_\lambda-(2L+1/\lambda)S+
         \alpha D (I-\alpha V_\lambda)^{-1}D\right]x\right\rangle .
$$
细核此式：$F(y,V)=y[(I-MyV)^{-1}-I]/M$（$M=0$ 取极限），展开逆阵到一次，精确二次余项取中间逆阵 $(I-MyV_\lambda)^{-1}$。一次漂移还用
$\beta^2(1/\lambda-1/\beta)=-(\lambda-\beta)+(\lambda-\beta)^2/\lambda$。
令 $R=(I-\alpha(1-\lambda)S)^{-1}$，则方括号算子恰为
$$
 \frac{w w^*}{1-\alpha\langle e,Re\rangle}
 -\frac{S}{\lambda}R[(1+\lambda(1+\varphi)L)I-\alpha S],
 \qquad w=(L-\alpha S)Re.
$$
可直接代 $D=Lee^*-\varphi S$ 和秩一逆阵核实，使用
$(1+\varphi)L(1-\lambda)+\varphi^2=1$。
现在 $w=(e-\varphi f_r)/(1-\lambda)$、
$1-\alpha\langle e,Re\rangle=(r-\lambda)/(1-\lambda)>0$，第二项中的
$R[(1+\lambda(1+\varphi)L)I-\alpha S]=(I-\lambda\varphi^2R)/(1-\lambda)$。
故二次余项非正正好就是 (6)。

## 4. 为什么 (6) 不能换成全算子序

即使固定一对不同的 $0<\lambda,\beta<1$，(6) 一般也不可能对所有 $x\in L^2(\nu)$ 成立。事实上，$L>0$ 故 $1-\varphi>0$，而 $f_r(0)=1$。取 $x=\mathbf 1_{(0,\delta)}$，当 $\delta\downarrow0$，(6) 左边与 $\delta^{2(1-\theta)}$ 同阶，右边绝对值至多为 $O(\delta^{2-\theta})$。故足够小的 $\delta$ 即给反向。由于 $I-MV_0$ 可逆，任意 $x$ 都来自某个向量 $h$，但这些 $h$ 未必具有 (3) 要求的形式。

这项否证仅排除要求切平面对任意向量成立的加强版；威胁 (6) 的任意小谱截断并不是当前固定的 (7)。仍可直接利用该特殊向量，或不经切线而验证平均 (4)。
