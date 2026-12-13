# J04　定号折点产生实球面：一片高标签上的四个低槽全部由 C 真覆盖

本页固定前序模型 [MultiplicationBudget/degree32/synthesis/README.md](https://github.com/nuodeng33/open-math-lean-studies/blob/ebd7f53001554bc0566b20fc881f3adabeaf2797/MultiplicationBudget/degree32/synthesis/README.md)（原综述分支 `codex/mf25-four-report-synthesis`，提交 `ebd7f53001554bc0566b20fc881f3adabeaf2797`）。采用[共同尾部](https://github.com/nuodeng33/open-math-lean-studies/blob/ebd7f53001554bc0566b20fc881f3adabeaf2797/MultiplicationBudget/degree32/synthesis/bc-common-tail.md)的有序 C 型；下文直接给六次乘法，不需要边界图、奇偶性或 J03 的投影结论。

## 1. 定理

对首一中心化实多项式 \(Y=X^{32}+\sum_{i=0}^{30}Y_iX^i\)，记
\[
 B=(Y_9,\ldots,Y_{30}),\quad \eta=Y_7,\quad
 y=(Y_8,Y_6,Y_5,Y_3),\quad E=\langle 1,X,X^2,X^4\rangle .
\]
此处 \(B\) 是 22 个目标系数，不是图名。取
\[
\begin{aligned}
 B_*={}&(239/6,-52982/3,300,-245767/42,-139,399,466,59,43,-54,-32,11/2,\\
       &-6,-75,-10,-52,-20,6,-10,18,-2,7),\\
 \eta_*={}&-32231/42 .
\end{aligned}
\]

存在 \(B_*\) 的一个 22 维实开邻域 \(\mathcal U\)、其上实解析函数 \(\psi\) 及常数 \(\delta>0\)，使 \(\psi(B_*)=\eta_*\) 且
\[
  B\in\mathcal U,\quad \psi(B)<\eta<\psi(B)+\delta
  \quad\Longrightarrow\quad
  \text{任意 }y\in\mathbb R^4\text{ 及任意四个 }E\text{ 槽均有真实 C 型六乘法电路。}     \tag{1}
\]
这是非空的 **23 维欧氏开片**，不是固定 \(B_*\) 的一条线。无需让 \(y\) 足够大，亦无需删除低槽的任何真闭例外集。对片内每个固定 \((B,\eta,Y_8)\) 和 \(E\) 槽，在 \((Y_6,Y_5,Y_3)\) 的一个稠密实开集上至少有四个不同的完整有序正则实原像。

(1) 的高标签并非所有一般实标签；即便欧氏开片 Zariski 稠密，也不能改称整个目标的欧氏稠密。下边界 \(\eta=\psi(B)\) 由极限至多直接保证闭包结论。本文不判定 \(d(6)\)。

## 2. 形状与六次原乘法

按常数项在前的顺序取 25 个形状坐标
\[
 x=(C_0,\ldots,C_6;\ r,l,k;\ t_0,t_1,t_2,t_4;\
        q,u_1,u_2,u_4;\ v_8,v_1,v_2,v_4;\ \theta_6,\theta_5,\theta_3).
\]
前 22 个记 \(\xi\)，后三个为 \(\theta\)。置
\[
\begin{aligned}
 C&=X^8+\sum_{i=0}^6 C_iX^i,\quad L=X^4+kX^2+lX+r,\\
 T&=t_0+t_1X+t_2X^2+t_4X^4+\theta_6X^6+\theta_5X^5+\theta_3X^3,\quad M=CL+T,\\
 U&=qC+u_1X+u_2X^2+u_4X^4,\quad V=v_8C+v_1X+v_2X^2+v_4X^4,\\
 Y^0&=C(M^2-U^2+V),\qquad
 Y=Y^0+wC+\beta T+E_0,\quad E_0\in E .
\end{aligned}                                                        \tag{2}
\]
与原图的变换为把原 \(V\) 取成 \(V+w-\beta L\)，原均值读出取 \(\beta\)。由首一除法可逆地从 \(C,M\) 恢复 \(L,T\)，且 \(M_7=C_3+C_6M_9+C_5M_{10}-2C_6C_5\)。因 \(C_7=0,\ \deg T\le6\)，高标签 \(H=(B,\eta)\) 完全由 \(Y^0\) 决定。

**真回读。** 写 \(A=C_6,\ D=C_5,\ \chi=C_3,\ h=\chi-Al-Dk+2kl\)。仅需 \(h\ne0\)。

1. 先作 \(X^2=X\cdot X,\ X^4=X^2X^2\)。
2. 取 \(z=AD/4-\chi/2\)，第三门为
\[
 (X^4+(A/2+1)X^2+(D/2+z)X)
 (X^4+(A/2-1)X^2+(D/2-z)X).
\]
其 8、6、5、3 槽分别为 \(1,A,D,\chi\)，差一个 \(E\) 读出就是 \(C\)。
3. 设
\[
 p_4=(l\theta_6+k\theta_5-\theta_3)/h,\quad
 p_2=\theta_6-(k-A)p_4,\quad p_1=\theta_5-(l-D)p_4 .
\]
第四门作 \((C+p_4X^4+p_2X^2+p_1X)L\)。从中减去 \(p_4 C\) 后与 \(M\) 的差在 \(E\)，故 \(M\) 可用。这里不除 \(\theta\) 的任何一个分量，\(\theta=0\) 也合法。
4. 第五门 \(Q_5=(M+U)(M-U)\)，第六门 \(C(Q_5+V+w-\beta L)\)。加 \(\beta M+E_0\) 即是 (2)。

所有常数、线性组合和标量乘法都是自由操作。球面上若某个余式方向的第六槽为零，仍使用同一构造，不套用除该槽的反求公式。

## 3. 精确折点

取有理中心
\[
 \begin{split}
 x_*={}&(-1,-2,-1,2,-1,-2,1;\ 1,2,2;\ -55/4,-2,1,2;\\
        &-2,0,0,1;\ -2,-169111/14,-83822/7,-249379/42;\ 0,0,0).
 \end{split}
\]
此时 \(h=12,\ q=-2,\ H(x_*)=(B_*,\eta_*)\)。程序用行表示输入方向，列表示输出系数，写
\[
 J=D H(x_*)=\begin{pmatrix}A_0&b_0\\ M_0&e_0\end{pmatrix}
\]
其中 \(A_0\) 是前 22 行与前 22 列。由 (2) 直接计算
\[
 \det A_0=-1816242683904,\quad \operatorname{rank}J=22,\quad
 \lambda=\binom{-A_0^{-1}b_0}{1},\quad J\lambda=0,\quad
 K=(-M_0A_0^{-1}\mid I_3),\quad KJ=0 .
\]
故 \((B,\theta)\) 是局部实解析坐标，记其下的第七槽为 \(\phi(B,\theta)\)。因最后三个方向由 \(K\) 给出，\(\partial_\theta\phi(B_*,0)=0\)。

固定 \(B_*\)，在方向 \(v\in\mathbb R^3\) 上的二次项是
\[
 v S v^{\mathsf T}
     =[s^2]\ H(x_*+s\,vK)\lambda .
\]
事实上沿固定 \(B\) 的真实路径，形状除了所写直线外还有二阶修正，其对二次项的贡献为一行向量乘 \(J\lambda=0\)；同时 \(H\lambda\) 在此路径与 \(\phi\) 只差常数。\(S\) 是 Hessian 的一半。三个顺序主子式为
\[
 \frac{50097519397}{501645312},\qquad
 \frac{13328227618219429}{33373459316736},\qquad
 \frac{263734175462175109061}{79295339336564736}.
\]
全正，故为严格正定折点。程序利用 (2) 的形状总次数至多五，以中心整差商提取一次和二次系数，再对三个基向量及两两之和极化；没有浮点阈值。

## 4. 球面在全部 22 个高方向上保持

在局部 \((B,\theta)\) 图缩小到一个 \(B_*\) 的开邻域与闭球 \(\|\theta\|\le r_0\) 的积，保持 \(h>0,\ q<0\)，且有 \(\partial^2_{\theta\theta}\phi\ge mI_3,\ m>0\)。固定 \(r_0\) 后再缩高位邻域，使 \(\|\partial_\theta\phi(B,0)\|\le mr_0/4\)。令 \(\psi(B)=\phi(B,0)\)。于是球面 \(\|\theta\|=r_0\) 上
\[
              \phi(B,\theta)\ge\psi(B)+mr_0^2/4 .
\]
取 \(\delta=mr_0^2/8\)。在 (1) 的整个开片中，对每一 \(n\in S^2\)，严格凸函数 \(s\mapsto\phi(B,sn)\) 在 0 低于 \(\eta\)，在 \(r_0\) 高于它。仅有一个 \(0<\rho(n)<r_0\) 满足等号，且径向导数至少为 \((\eta-\psi(B))/\rho(n)>0\)。所以 \(\theta=\rho(n)n\) 给出光滑紧实球面，其方向映射即 \(n\mapsto n\)。不需要高位形状曲面的其它分量紧或光滑。

## 5. 低槽：度为二的真表示

固定开片中的高位，任给 \(Y_8\)。把 (2) 的形状取在上述球面，设
\[
 w(n)=Y_8-Y^0_8(n),\qquad
 f(n)=\big(Y^0(n)+w(n)C(n)\big)|_{6,5,3}.
\]
因为 \(C_8=1,\ T_8=0\)，恰好命中第八槽。待命中的其余三槽现在是
\[
 F:S^2\times\mathbb R\longrightarrow\mathbb R^3,\qquad
 F(n,t)=f(n)+tn,\qquad \beta=t/\rho(n).                         \tag{3}
\]

**存在性的短证。** 对任意 \(y'\in\mathbb R^3\)，\(y'-f(n)\) 在 \(n^\perp\) 上的投影是球面上的连续切向量场，存在零点。否则归一成单位切向量 \(u(n)\)，则 \(\cos(\pi s)n+\sin(\pi s)u(n)\) 把恒等映射同伦到对径映射，违反度 \(1\ne-1\)。在零点取 \(t=\langle y'-f(n),n\rangle\) 即解 (3)。更一般地，只要有紧闭有向实曲面且余式方向非零，方向映射到球面的度为 \(d\ne0\)，拉回切丛的 Euler 数就是 \(2d\ne0\)，也足够。本例无需此一般化。

**计数与定向。** 给 \(S^2\) 边界定向，积上先球面后实轴。由 \(\|sf(n)+tn\|\ge|t|-\|f\|_\infty\)，\(0\le s\le1\) 给出一致固有同伦。对非零 \(y'\)，\(tn=y'\) 恰有两解 \(t=\pm\|y'\|,\ n=y'/t\)。取正向切基 \(e_1,e_2\)，则
\(\det(t e_1,t e_2,n)=t^2>0\)；两点都贡献正一。故 (3) 的固有度为二。等价地，对紧支撑三形式沿此同伦用 Stokes，拉回积分不变；在任一正则值的小球取积分为一的形式，按逆函数定理分片即得同一有向计数。

(3) 的正则值稠密（Sard 定理），又因固有性，临界值集闭。正则值至少有两个不同的 \((n,t)\)。由第 4 节非零径向导数，\((\eta,n)\) 可代替 \(\theta\)；由 \(\rho>0\)，\(t\) 可代替 \(\beta\)；\(w\) 与低读出可分别换成 \(Y_8\) 和 \(E\) 槽。换元均局部可逆，故这里是**完整 C 图**的正则原像。两点均在 \(q<0\) 的形状图，反号 \(U\mapsto-U\) 再给两点 \(q>0\)，仍正则。最后用 \(E_0\) 填回四个自由读出。这里的四是有序原像下界，不是所有目标的精确计数。

## 6. 复现与限制

同目录执行 `python3 -B verify-j04-sphere.py`，Python 3.11+ 和 `python-flint==0.9.0`，无需仓库文件。将固定提交的 `MultiplicationBudget/degree32/synthesis` 放入 `PYTHONPATH` 后可追加 `--cross`：用上游 `tail_signs.output`、另一套六节点插值复核 31 个方向的一次、二次系数，以及带读出的原图。核心行列式与二次型为精确有理数；局部反解与拓扑论证是经典证明，未做端到端 Lean。开片的宽度为存在量，本页未声称有效数值半径。这个充分条件没有证明每个一般高标签上都存在这样的球面。
