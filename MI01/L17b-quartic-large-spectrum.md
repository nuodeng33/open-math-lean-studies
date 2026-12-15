# L17b：下界 $p=8/5$ 的显式全局最坏点谱窗

**定理。** 固定两个正的有限块行输出维数 $m,n$，不限制有限列数或各列相容有限宽度。若
$\|T\|_p^2/\|C_p(T)\|_p^2$ 的全局最小值严格小于一，$p=8/5$，则**每个**达到它的实现都满足
$$
 S=C_p(T)C_p(T)^\top,\quad H=S^{1/5},\qquad
 \boxed{\quad r=\frac{\lambda_{\min}(H)}{\lambda_{\max}(H)}<\frac56,
 \qquad \frac{\lambda_{\min}(S)}{\lambda_{\max}(S)}<\frac{3125}{7776}.\quad} \tag{1}
$$
三独立射线部分不依赖外部 Signed/Opposite；任意实现部分使用 [D01](D01-davis-source-audit.md) 复核的 Davis **Opposite** 及 [U54](U54-quartic-no-mismatch.md)。实、复矩形均可，经典证明附精确符号复核，未 Lean。结论不等价于对一切给定 $r\ge 5/6$ 的输入直接成立比较。

## 1. 三射线

在 [L17a](L17a-dual-moment-large-spectrum.md) §§1–2 的下界情形取 $t=4,j=5,K=3,s=4/3$。这里不取可动幂，改用 $a=b=2$：由
$\mathcal D_4=2\mathcal C+\mathcal W_2$（逐谱对展开）及 [L05](L05-three-ray-lower-bound.md) (7)–(8)，有 $\mathcal W_2(W)<\mathcal W_2(H)$。故 L17a 的 (2)–(4) 原样成立，不用该稿 §3 的四单幂基。

按 L17a 归一 $H$ 的两谱值为 $1,r$，短行质量 $0<w\le1/2$。置
$$
 D_h=w+(1-w)r^h,\quad \ell^3=1+r^3-D_3,\quad B=r^3/\ell^3,\quad C=D_3-B,\quad
 G_y(x)=\frac{x^3}{x^2+xy+y^2},\quad
 F_y(x)=\frac{2 x^4 y^4}{x^4+x^3y+x^2y^2+xy^3+y^4}.
$$
只需 $\lambda>0,\mu\ge0$ 及实 $\delta,E$ 使
$$
 \Pi(x)=f_0(x)-2\lambda D_2 x^2+\delta x^4+\mu Z_\pm(x)+E,\qquad
 f_0=w F_1+(1-w)F_r,\quad
 Z_-=sD_3^{1/3}x^3,\quad Z_+=s(Bx+CG_\ell(x))
$$
在 $1,r$ 双零，其余 $x\ge0$ 严格正。以下反设 $5/6\le r<1$。对每个 $f$ 定义 Hermite 系数
$$
 f(x)+A_f x^2+B_f x^3+C_f x^4+E_f=(x-1)^2(x-r)^2\Psi_f(x)
$$
使两处值与导数为零。系数唯一性见 [U52](U52-quartic-angular-window.md) (3)；该稿 §2 的线性与 $G_\ell$ 校准项直接适用，因 $5/6>17/25$。即
$$
 A_x,A_{G_\ell}<0,\quad B_x=1/r,\quad |B_{G_\ell}|<1,\quad
 \Psi_x=-1/(2r(1+r)),\quad \Psi_{G_\ell}>0 .
$$

对本稿的新正核 $F_y$，精确代数给出
$$
 \begin{aligned}
 & A_{F_1}, A_{F_r}<0,\quad \Psi_{F_1}>2/25,\quad \Psi_{F_r}>0,\\
 & B_{f_0}=\frac{2(r-1)R}{5T^2}\big((1+r^2)w-r^2\big),\qquad
 0<R/(5T^2)<1,\\
 & R=2r^6+12r^5+24r^4+29r^3+24r^2+12r+2,\qquad T=1+r+r^2+r^3+r^4.
 \end{aligned}                                                       \tag{2}
$$
证书 [check_l17b.py](check_l17b.py) 解两节点值与导数的四阶线性方程；将 $\Psi_{F_y}$ 减去相应下界后乘 $F_y$ 的正分母，余下四次多项式逐系数验证。每个待验符号在 $r=(5/6+u)/(1+u)$ 代入后约分，分子分母均有正常数和正首项、其他系数非负。故是全区间有理证明，不是网格。复现：本目录运行 <code>python3 -IB check_l17b.py</code>、<code>python3 -IB check_U52.py</code>，Python 3 与 SymPy，需启用断言。

若 $w\le w_c=r^2/(1+r^2)$，取负号，$\mu=B_{f_0}/(sD_3^{1/3})\ge0$，令 $f=f_0$。若 $w>w_c$，取正号。由于
$$
 r C/B=w(1-w)(1-r^3)^2/r^2<1/8,
$$
可取 $\theta=-B_{f_0}/(B/r+C B_{G_\ell})>0,\ \mu=\theta/s,\ f=f_0+\theta(Bx+C G_\ell)$，此时 $B_f=0$。由 $w>w_c>2/5,\ w\le1/2$ 和 (2)，
$$
 \frac{\theta B}{2r(1+r)}
 \le\frac{4|B_{f_0}|}{7(1+r)}
 \le\frac47(1-r)^2 <\frac4{125}<\Psi_{f_0}.
$$
故 $\Psi_f>0$。两支均取 $\lambda=-A_f/(2D_2)>0,\ \delta=C_f,\ E=E_f$，即得 $\Pi=(x-1)^2(x-r)^2\Psi_f$，由 L17a §2 矛盾。这也排除了阈值等号。

## 2. 任意实现，含两列

仍固定**同一组**输出维数 $m,n$，允许全部有限列宽及列数。给定任意严格全局最坏实现，按 [L01](L01-positive-signed-span.md) §2 取正则参数零，沿标量列外积的线性依赖消列，保持 $S$ 不变。每次由迹幂凹性取不增端点；全局性使其仍是同一最小值。继续至列外积独立，故至多三列且 $r$ 不变。严格最坏点有 $S\succ0$，故至少两列。三列由 §1 处理。

在余下的两列上，令 $C_p=C_p(T),\ J=S^{-1/5}C_p$，这是真实标量梯度，未取绝对值或乘以逐项符号。若有非正槽，则至多一列两槽都严格正，直接与 [Davis 的 Opposite 定理](https://itsdavis.com/solved-conjectures/results/audenaert-norm-compression/opposite/) 冲突（固定来源与使用范围见 D01）。余下 $J>0$，事实上以下仅需 $J\ge0$。

令 $\lambda_*=\min\|T\|_p^p/\|C_p(T)\|_p^p<1$，仍遍历**全部**列数和相容列宽。按 [L03](L03-dual-transfer.md) §§1–2，$q=8/3$、$D=Q^{p/2-1}T$（$Q=TT^*$，负幂在支撑取值）满足
$$
 C_q(D)=\lambda_*J,\quad
 \frac{\|D\|_q^2}{\|C_q(D)\|_q^2}=\lambda_*^{-2/p}
 =\max_{X\ne0}\frac{\|X\|_q^2}{\|C_q(X)\|_q^2}>1.
$$
等号右端的上界是用同输出、与任意 $X$ 同形的测试表作块 Hölder 再作标量 Hölder 得出，非仅仅构造某一个上界违例。没有放大输出后把原极值当作新极值。又 $J J^\top=S^{3/5}$，故
$$
 \big(C_q(D)C_q(D)^\top\big)^{1/3}=\lambda_*^{2/3}H.
$$
[U54](U54-quartic-no-mismatch.md) 在该 $m,n$ 上给 $r<17/25<5/6$，完成 (1)。

**非显式附带推论。** 对每个固定 $t>3$，L17a 的下界大谱排除同样可扩至任意严格最坏实现：上述消列与 Opposite 不变，非负转移时 $q=2t/(t-1)$，$JJ^\top=S^{p-1}=H^{t-1}$。若 $r\to1$，则 $H^{t-1}$ 的行 Gram 对角比趋 1、标准化非对角趋零；这与 [L08j](L08j-all-orthogonal.md) 对 $V=C_q(D)$ 的上界比较冲突。此处只声称阈值依赖固定 $t$。
