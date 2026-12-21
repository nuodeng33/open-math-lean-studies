# 有序 B 端点索引

统一用 [B-EIGHT](B-EIGHT.md) 的 \(p=A-2k,\ q=B-2l,\ H=S_{14}S_{13}-4S_{11}/3,\ h=5pq/8-H/2\)。
默认目标有界、极限 \(Y=S_{13},H\) 非零；除明确指出外取 \(h\) 的绝对值有正下界。
**前十行**指七个梯度加第八行 \(\mathcal Q\)，再加
\(W_6-\zeta C_6,W_5-\zeta C_5\)，其中 \(W=\pi_D(U'')\)，
\(C=\pi_D(D_0L-P)\)。排除端点时往往只需前八行加
\(M_5=C_6W_5-C_5W_6\)；读出存在性时仍需恢复 \(\zeta\)。
有限旗只指 p、q 有限，不限制 \(\theta\)。
完整商余系统的统一结论见[有界旗定理](B-FLAGS.md)。
下表的物理系数是在该区主导的尺度
\(\max(|p|^{1/2},|q|^{1/3})\) 下逐次首一化后第一十二次因子的系数。

| 极限 | 已核结论 | 范围与限制 |
|---|---|---|
| \(\lvert q\rvert\to\infty,\ p=o(\lvert q\rvert^{2/3})\) | [Q](B-ANGLE-Q.md) 排物理有界端；物理无界端按 \(\beta=pq/h\) 的极限分 [QOUT](B-ANGLE-QOUT.md)、[QZERO](B-ANGLE-QZERO.md)、[QINFTY](B-ANGLE-QINFTY.md)。仅余 [ESCAPE](B-ANGLE-ESCAPE.md) 的 51 个方向，须 pq 非零有限且末行不零 | 对有界目标且极限 H 非零，允许 \(h\to0\)，只要求每项 \(h\ne0\) |
| \(\lvert p\rvert,\lvert q\rvert\to\infty,\ q=o(\lvert p\rvert^{3/2})\) | [EVEN](B-ANGLE-EVEN.md) 排物理有界端，[OUT](B-ANGLE-OUT.md) 排物理无界端，合计无实端 | 无 |
| \(\lvert p\rvert\to\infty,\ q\to0\) | [PZERO](B-ANGLE-PZERO.md) 只余 ESCAPE 的 51 个方向，末行均不零 | 允许 \(h\to0\)，各项取 \(h\ne0\) |
| \(\lvert p\rvert\to\infty,\ q\) 趋非零有限值 | [一般参数](B-P-PARAMETER.md) 排除物理有界端，[PREAL](B-ANGLE-PREAL.md) 排除物理无界端 | 使用完整真商，包括第三槽 |
| \(\lvert q\rvert\asymp\lvert p\rvert^{3/2}\to\infty\) | [MONOMIAL](B-MONOMIAL.md) 排除完整商余实逆，含物理有界与无界两端 | 不排除只配平前十行 |
| 有限旗，\(pq\ne0,\lvert\theta\rvert\to\infty\) | [ANGLES](B-ANGLES.md) 给权内非塌缩指标，八行只有十一条普通壁和一条降秩壁。[ROWS](B-ANGLE-ROWS.md) 排降秩端并计普通壁 | 含末行时 [B-THETA](B-THETA.md) 排除所有速度，允许 h 趋零 |
| 有限旗，\(pq=0,\lvert\theta\rvert\to\infty\) | [ZERO](B-ANGLE-ZERO.md) 排权内非塌缩八行 | 含末行仍由 B-THETA 排除 |

以下仍列两种单旗的共同首式，特别用于解释为什么 51 个方向在 p 旗和 q 旗相同。

## 1　两类统一的无界单旗

原变量使用 B-SEVEN 的 \(u,v,d,w,s,e,t,\theta\)，
令 \(\mathcal X=v-(A-k)u,\ \mathcal Y=d-(B-l)u\)。
取主旗 \(P\) 为发散较快的一面（这里 P 仅作数值符号）：

* 若 \(P=p\to\pm\infty,\ q\to0\)，令 \(X_1=\mathcal X,X_2=\mathcal Y,s_1=s,s_2=e,\ \gamma=Y/1024\)；
* 若 \(P=q\to\pm\infty,\ p=o(|q|^{2/3})\)，令 \(X_1=\mathcal Y,X_2=\mathcal X,s_1=e,s_2=s,\ \gamma=-1/256\)，商的第 6、5 槽也作相同交换。

取正尺度
\[
 S=\max\left(\left|\frac{P^3}h\right|,|u|,\sqrt{|w|},\sqrt[3]{|t|},
 |\theta/h|,|X_1/P|,|P X_2/h|,\sqrt{|s_1/P|},\sqrt{|P s_2/h|}\right).
\]
记
\[
 a=u/S,\ z=w/S^2,\ b=t/S^3,\ d_*=\gamma P^3/(hS),\quad v_*=\theta/(hS)+d_*,
\quad (x,r)=\left(\frac{X_1}{PS},\frac{s_1}{PS^2}\right),\
 (y,j)=\left(\frac{P X_2}{hS},\frac{P s_2}{hS^2}\right).
\]
所有这些比有界，以下指其子列极限。
注意 \(y,j\) 是 B-ANGLE-ESCAPE 的相应量乘 \(\beta=pq/h\)，
故本式在 \(\beta=0\) 仍合法。

**必要条件。** 若 \(a\ne0\)，则 \(d_*\ne0\) 且以 a 为单位改写后，
必为 B-ANGLE-ESCAPE 的 51 个普通方向之一。特别 \(\beta\ne0,8/5\)。
若 \(a=0\)，则 \(z=0\)。若还 \(d_*\ne0\)，
则 \(x=r=0\)，\(v_*=0\) 或 \(10d_*\)；
\(v_*=10d_*\) 时还须 \(y=4d_*\)，
\(b\ne0\) 时更有 \(j=v_*=0\)。

**核对。** B-ANGLE-ESCAPE 的两类余次上界仍适用。
对 p 主导有 \(h=o(p)\)，物理余次 \(j_0\) 为奇数时系数至多
\(O(|p|^{(j_0-3)/2})\)，偶数时至多 \(O(|p|^{j_0/2})\)。
对 q 主导有 \(h=o(|q|^{5/3})\)，任一余次至多
\(O(|q|^{j_0/3})\)。这对基本系数逐个成立，乘积下保持。
在 q 主导时 \(h/q=o(|q|^{2/3})\)，在 p 主导时 \(h/p=o(1)\)，
因而新小槽的定义不影响界。
对 \(\Phi_i\) 有 \(j_0=33-4i\)，势除 \(h S^7\) 后，
\(i\le5\) 的每项对 \(|d_*|\) 的比至多为常数乘
\[
 (|p|^2/S)^{6-i}\quad\text{或}\quad(|q|^{4/3}/S)^{6-i},
\]
故皆为 \(o(|d_*|)\)。\(i=6\) 的最高 p 或 q 次仍是原两组取项，
\(i=7\) 的多项式不变。商按 §1 同一卷积，p 主导时
第 6、5、3 槽余次从 \(2,3,5\) 起，尺度因子 \(p,h/p,h\)；
q 主导时按第 5、6、3 槽余次从 \(3,2,5\) 起，因子 \(q,h/q,h\)。
第一槽第一次降权分别严格低 \(o(|d_*|)\)，后两槽第一次降权的最高项仍如
B-ANGLE-ESCAPE。再降一次皆多乘 \(o(1)\)。
以上均为有界角上的系数估计，可导。

\(a\ne0\) 时以原 u 作单位，记 \(d=d_*/a,v=v_*/a\)。
七式是 B-ANGLE-ESCAPE (2)，把
\[
 P_*=\widehat H+\beta(R_0+g^t U)+g^t W'+U^t M W',
 \qquad U=(x,r),\quad W'=(y,j)
\]
用作首势，即无需除以 \(\beta\)。
若 \(D\ne0\)，有 \(U=-M^{-1}g+o(|d|)\)，
\(W'=\beta U-dM^{-1}\nabla\psi+o(|d|)\)。
因而纵使 \(d\to0\)，也可先在第十行的叉积首式除以 d，
仍须满足该页 (5)。第九、十行交换时只改变叉积符号。
该页的 Cramer、结式和区间排除全未在必要步骤除 d 或 \(\beta\)，
只在 691 次的真角已核实两者非零后才除。
故无新根。若 \(D=0,d\ne0\)，该页的降秩论证也用的是
\(y,j\) 已吸收 \(\beta\) 的量。
若 \(D=0,d=0\)，B-ANGLES (3) 仍适用，改取
\(N=xy,\ S=\beta x+y\)；
\(\mathscr Q=0\) 的一个候选参数在无实角区，负根因叉积首项非零排除。

若 \(a=0,z\ne0\)，按加权伸缩可取 \(z=1\)（允许复伸缩）。
双线性阵和 \(g\) 如 B-ANGLES §1，\(g=(z^3,0)^t\)。
奇异时不相容，否则先解 \(U,W'\)；与上段相同可保留叉积除 d 的必要条件。
在齐次式中求 a,z,b 三个偏导，它们对 \(\beta,v_*,d_*\) 线性。
同目录 b_angle_flat.py 验证四个 Cramer 子式的公因子只来自 \(4b^2+3=0\)，
而代入第八行与上述叉积后的两分子对 b 互素。
当 \(a=z=0,d_*\ne0\) 时，若 \(b\ne0\)，
首势在此为 \(b^2v_*+2brj+d_*(256b x^3-256r^3/3)\)，
由 \(j,x,r,b\) 行得 \(r=x=j=v_*=0\)。
若 \(b=0\)，依次由 \(r,b\) 行得 \(r=x=0\)。
第八行给 \(v_*(v_*-10d_*)=0\)，叉积行给 \(v_*^3(y-4d_*)=0\)。

## 2　已核验文件

在 DIRECT-MF-19 内运行同名核验器。B-ANGLES 与 b_angles.py，
B-ANGLE-ZERO 与 b_angle_zero.py，
B-ANGLE-ROWS 与 b_angle_rows.py，
B-ANGLE-ESCAPE 与 b_angle_escape.py，
B-ANGLE-EVEN 与 b_angle_even.py，以及本索引的 b_angle_flat.py。
需让 Python 路径含 DIRECT-MF-19；纯偶页还需 msolve 0.9.4。
本轮 [八份实跑结果](b-unbalanced-replay.txt) 包括 b_angle_out、b_angle_pzero、b_angle_q、
b_angle_qout、b_angle_qzero 和 b_angle_qinfty。另见 [一般参数与纯偶特例](b-p-parameter-replay.txt)。
这里只按 \(M_5\) 投影陈述；一般斜投影的有限两旗普通壁最高行
换成 \(-3h L_3(q n_1-p n_2)\)，无界单旗的竞争行也会相应改变。

## 3　两旗积发散而角尺度超大

在 \(|pq|\to\infty\) 时用
\[
 S_0=|p|^2+\frac{|p|^3+|q|^3}{|h|},
\qquad
 S=\max(S_0,|u|,\sqrt{|w|},\sqrt[3]{|t|},|\theta/h|,
 |\mathcal X/p|,|\mathcal Y/q|,\sqrt{|s/p|},\sqrt{|e/q|}).
\]
若 \(S\gg S_0\)，则前八行即迫 \(u/S,w/S^2\to0\)。
确实 \(\beta\to8/5\)，旧七次首势和第八行首式照用。
§1 未覆盖的只有 \(|q|\) 有下界、\(|q|=O(|p|^{3/2})\)；
此时偶余次 \(j_0\) 上界 \(O(|p|^{j_0/2})\)，
奇余次上界 \(O(|q||p|^{(j_0-3)/2})\)，
故降权皆严格小。\(u/S\ne0\) 时由 B-ANGLES 对 \(8/5\)
的逐项核验排除 \(Q=0\)，包括 \(V=0\) 的守卫。
\(u/S=0,w/S^2\ne0\) 时的消元见 §1，或直接用 B-ANGLES 的两行；
若 \(\theta/(hS)=0\) 则
\((40b^2+12z^3)b=4b^2-3z^3=0\) 不可能。
