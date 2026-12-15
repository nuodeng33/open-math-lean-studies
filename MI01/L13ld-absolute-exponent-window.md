# L13l-d：近正交真下界的上端指数窗，可与行比下限解耦

**定理。** 存在绝对常数 $p_*<2$，使得
$$
  \forall\,p\in[p_*,2),\quad \forall\,\delta\in(0,1],\quad
  \exists\,h_0(p,\delta)>0
$$
有如下结论。任取有限相容的两块行、任意有限多块列的复矩形块阵 $T$。
令 $C_{\rm orig}=(\|T_{ij}\|_p)$、$V=J_p(C_{\rm orig})$，其中 $J_p$
将奇异值 $s$ 换成 $s^{p-1}$。若 $V$ 两行非零、短行长与长行长的比至少
$\delta$、行余弦至多 $h_0(p,\delta)$，则
$$
                       \boxed{\ \|T\|_p\ge\|C_{\rm orig}\|_p\ } .
$$
也可改在 $C_{\rm orig}$ 上要求相同形式的条件，调整角宽即可。
无块维数、秩、正斜率、负槽个数或列质量下限约束。

这里 **$p_*$ 不依赖 $\delta$，角宽仍可依赖 $\delta$ 和 $p$**。
这不是任意短行的一致角宽，也不声称 $p_*=9/5$ 或任一显式阈值。
一般角和 MI-01 全域仍未解决。下述为经典推导，未 Lean，未作首创判断。

## 1. 量词交换发生在未扰动标量靶，而不在矩阵极限

全程按 [L13k 勘误](L13k-erratum.md) 及 [L08ra 勘误](L08ra-erratum.md)：
只用 (2′)、(3′) 和其后的修复分解，**不用**原 L13k (2)、(3)、§4 的粗界。
使用 [L13k](L13k-scalar-budget.md) (1)、(5) 和
[L13lb](L13lb-curvature-concentration.md) §1 的记号。
写 $K\ge8,\ t=K+1,\ p=2t/(t+1)$，先令 $\epsilon=0$。

我们断言：存在**绝对** $K_0$，使对任意实 $K\ge K_0$、$1/K\le a\le1$、
$0<\sigma<1$、$1<X<\infty$，以及任意有限
$$
  0<\lambda_j\le1,\qquad \pi_j>0,\qquad
  \sum\pi_j=1,\qquad \sum\pi_j/\lambda_j\le1/\beta,\quad
       \beta=ag/(1+ag),
$$
用 $b_j=G_t(\lambda_j)/H,\ H=\sum\pi_jG_t(\lambda_j)$，都有
$$
           \sum_j\pi_j X F_j(X)< XG_K(aX)/g .             \tag{1}
$$
这里容许 $\lambda_j=1$，用 [L08r](L08r-jacobi-remainder.md) (3)
作连续定义。所引 Jacobi 切线在开端点证明后，按单列连续性在
$\lambda_j=1$ 仍可取用，所有分母按修正预算严格正。
不需要在 (1) 中预给 $a^K$ 或 $\sigma(1-\sigma)$ 的正下界。

**证明。** 若不存在，取 $K\to\infty$ 的违反序列。依次抽取子列：
 
1. 若 $L=t(1-a)$ 有界，则 $\alpha=-K\log a$ 有界。按
   [L13l](L13l-identric-window.md) §§1–5 得 (1)，矛盾。
   这里仅使用该稿的标量估计，不取任何依赖 $\delta$ 的矩阵常数。
2. 余下 $L\to\infty$。若 $y=t\log X$ 有界，
   [L13la](L13la-jacobi-stability.md) 给真实向量切线。
   按 L08r §3 求和，由 [L08ra](L08ra-shifted-center.md) 更正后的
   严格中心式对每个单独参数点给 (1)。这里不要求中心余量沿序列一致。
3. 余下 $y\to\infty$。写 $b=a^K,\ T_0=e^{-y}$（即 L13lb 的 $T$）。
   若有固定 $N>0$ 使 $T_0/b\le L^N$ 在无穷多项成立，
   取该子列，由 [L13lc](L13lc-edge-resolvent.md) 得矛盾。
   否则对每个固定 $N$ 最终 $T_0/b>L^N$，
   于是 $b/T_0=o(L^{-M})$ 对每个固定 $M$ 成立（取 $N=M+1$）。
   正是 L13lb §3 的情形，同样矛盾。

这就证明断言。这里 $K_0$ 来自同时排除任意违反序列，不是逐个行比取阈值再擅自交换量词。

## 2. 固定指数后获得一致余量与谐预算扰动

现在固定任意 $K\ge K_0$，并固定 $1/K\le a\le1$、$\sigma$
在 $(0,1)$ 中的任意给定紧区间。我们需要的是对同一分摊参数，
某个 $\epsilon_0,c>0$ 使
$$
 \sum_j\pi_j F_j(X)\le\frac{G_K(aX)}g
   -c(1+X)^{K-1}\left(\frac{X-1}{X+1}\right)^2,\quad X>0,
 \qquad \sum\pi_j/\lambda_j\le1/\beta+\epsilon/(ag),\quad
              0\le\epsilon\le\epsilon_0 .                  \tag{2}
$$
常数只在此处才允许依赖固定指数和参数界。整个 $X\le1$ 用更正引用后的
[L13kd](L13kd-reciprocal-half.md)，等谱邻域用 Young 修正后的
[L13ka](L13ka-diagonal-spectral-jet.md)，$X$ 充分大用
[L13ke](L13ke-weighted-tail.md) 的加权切线。这些均允许一致小扰动。

余下为 $X>1$ 的固定紧区间。若没有一致正差及充分小的扰动范围，
取 $\epsilon\to0$、差的上极限不正的序列（差取右侧主项减左侧）。
在每一项先固定其实际 $H$，保留下列三个量的均值：
$$
       \left(1/\lambda,\quad G_t(\lambda),\quad
                         X F_\lambda(X;H)\right).
$$
至多四个支点已经足够：若更多，三坐标增添首坐标 $1$ 后线性相关，
按非零依赖向量平移权重直至至少一个权重为零，迭代即可。
第二坐标保证重算 $H$ 恰为原值，故第三坐标没有因压缩而变动。

取子列使参数、权重与支点均收敛。$H$ 连续，$XF_\lambda$ 由 L08r (3)
在该紧区间对 $\lambda\in[0,1]$ 连续且一致有界：
$V_\lambda$ 算子范数连续，按修正预算 $tA/H<1$ 一致离开 $1$。
$\lambda\to0$ 的支点因倒数矩有界只能有零极限质量，可删除。
其余正质量支点满足极限谐上界，因为删除的倒数矩贡献非负。
这就得到 (1) 的一组违反参数，矛盾。由紧区间权有界，得 (2)。

## 3. 还原真实块阵

令 $p_*=2(K_0+1)/(K_0+2)$。对固定 $p,\delta$，沿用
[L13f](L13f-net-negative-shorter-row.md) §1 的分组和归一化。
$h=0$ 或两组净质量均非负已知；净负在短行由 L13f 处理。
余下排列使第 $G$ 组净负、$a=A/B\le1$，其中 $A,B$ 为
$(VV^\top)^{1/K}$ 的对角元。$h$ 充分小时 $a$ 在正紧区间内；
按 L13f (2)，若 $n-v_{\rm act}$ 足够小，则用
[L13d](L13d-signed-zero-neighborhood.md)，否则
$\sigma=nG_K(a)/a^K$ 在 $(0,1)$ 的紧区间内。
若 $a\le1/K$，因 $g\le G_t(a)\le1/(1-a)$，
$Z=ag\le1/(K-1)$，可用 [L13g](L13g-transposed-saddle-harmonic.md)
第一条，无正斜率限制。若 $a\ge1/K$，取 §2 的常数；
由 L13f (2)，真实谐扰动为 $O(k^2)$，故可足够小。

采用 L13k (1) 的同一组 $b_j,r_j,e_j$，修正预算 (2′)
保证 [L13j](L13j-moving-projection-target.md) (1)。
由本稿 (2) 和 L13k §3（正分母用勘误），得到 L13j (4)。
该稿 §§3 以后与 [L08q](L08q-projected-trace-recovery.md) 依次恢复
同一双谱分摊、矩阵迹预算、锚定和负试探的相对余差，
缩小行余弦即得所述真下界。
所有阈值取各有限分支中的较小者，只依赖 $p,\delta$。
最后由 $VV^\top=(C_{\rm orig}C_{\rm orig}^\top)^{p-1}$，
如 L13l §6，改为原表上的条件仅须把 $\delta$ 换成 $\delta/2$
并调整角宽。这里没有令行比真正退化后仍使用同一个矩阵紧性常数。
