# L08q：奇异值投影的迹预算及二维分摊后的全尺度恢复

**作用。** 本文证明一个新的迹级变分接口和相对误差引理。它不需要不同谱坐标共享一个投影向量，也不把逐坐标 Cauchy–Schwarz 当成 Loewner 序。若净负组比较能给出下述二维谐分摊和单中心余差，则可恢复 [L13f](L13f-net-negative-shorter-row.md) 中 (10) 的全部 $K$ 与列方差，右权直接为原来的 $Q$。**本文本身不证明那条二维谐分摊**，也不由此宣称新的原题覆盖。经典证明，未 Lean。

## 1. 一个顺序不能反过来的投影

设 $K\ge2,\ t=K+1,\ \theta=1/t,\ \eta=1-\theta,\ q=2t/K$。取
$$
 d\mu(\lambda)=(\sin\pi\theta/\pi)\lambda^{\theta-1}\,d\lambda,\qquad
 f_c(\lambda)=\lambda/(c+\lambda).
$$
于是 $c^\theta=\int c/(c+\lambda)\,d\mu$，
$\int \lambda/(c+\lambda)^2\,d\mu=\theta c^{-\eta}$。
取同阶正定阵 $P,Q$，补零后的任意方阵 $N=L\,\mathrm{diag}(n_i)W^*$ 用酉奇异值分解，定义
$$
 N_\lambda=L\,\mathrm{diag}(n_i f_{n_i^q}(\lambda))W^*,\qquad
 \mathcal P_Q N=\theta^{-1}\int N_\lambda Q^{K/2}(Q^t+\lambda)^{-1}\,d\mu .
$$
零奇异值对应的 $N_\lambda$ 系数直接取零。则
$$
 \|\mathcal P_Q N\|_{\rm op}\le1,\qquad
 \operatorname{tr} U^t(\mathcal P_Q N)^*(\mathcal P_Q N)\le\operatorname{tr} U^t\quad(U\succeq0).
 \tag{1}
$$
事实上，$Q$ 的谱基记为 $B$，谱值为 $y_k$；$L^*(\mathcal P_Q N)B$ 为 $W^*B$ 按项乘
$$
 \left\langle v_{n_i^q},v_{y_k^t}\right\rangle_{L^2(d\mu)},\qquad
 v_c(\lambda)=\frac{c^{\eta/2}\sqrt{\lambda}}{\sqrt{\theta}(c+\lambda)} .
$$
这里 $v_0=0$，其余为单位向量；用了 $q\eta/2=1$。该乘法是左右以 $e_i\mapsto e_i\otimes v_{n_i^q}$ 和 $e_k\mapsto e_k\otimes v_{y_k^t}$ 作压缩，故为收缩。不要求 $U$ 与 $Q$ 交换。

必须先用上述**具体**的 $N_\lambda$ 进入 (1)，才可把新式下估为自由变量的下确界。一般不成立的是：对任意向量组 $u_i$，由 $\|v_i\|=1$ 推出
$[\langle v_i,v_j\rangle\langle u_i,u_j\rangle]\succeq[\langle u_i,v_i\rangle\langle v_j,u_j\rangle]$。
取两个正交单位向量 $u_i=v_i$，左边为单位阵，右边为全一阵，已反例。

记 $F(N)=\operatorname{tr}|N|^q,\ X_P=P^{K/2},\ Y_Q=Q^{K/2}$，
$K_{X_P}(N)=\theta F(X_P)+\eta F(N)-\operatorname{tr}P NN^*$，
$K_{Y_Q}(N^*)$ 同理。先取 $N$ 可逆。在 $P,Q$ 的双谱基，$x,y>0$ 为谱值，$\xi=N_{xy}$，则
$$
 \begin{aligned}
 K_{X_P}(N)&=\sum_{x,y}\int(1+x^t/\lambda)\,
                    |(N_\lambda)_{xy}-f_{x^t}(\lambda)\xi|^2\,d\mu,\\
 K_{Y_Q}(N^*)&=\sum_{x,y}\int(1+y^t/\lambda)\,
                    |(N_\lambda)_{xy}-f_{y^t}(\lambda)\xi|^2\,d\mu .
 \end{aligned}\tag{2}
$$
因为 $\int N_\lambda N_\lambda^*\,d\mu/\lambda=\theta I$，反序亦然；
$\int\|N-N_\lambda\|_2^2d\mu=\eta F(N)$，下标 $2$ 为 Hilbert–Schmidt 范数。分别以 $P^t,Q^t$ 作权配方即得。奇异 $N$ 时第一条积分恒等式中的单位阵换成相应支撑投影，(2) 直接写等号会漏掉正迹项；可以先对可逆 $N$ 证明最终只含连续量的估计，再取极限。也可逐项保留漏掉的两项
$\theta\operatorname{tr}P^t\Pi_{\ker N^*},\theta\operatorname{tr}Q^t\Pi_{\ker N}$。

## 2. 逐谱坐标和受限最小值

按 $y$ 归一，置 $X=x/y,\ \lambda=y^t l,\ u(l)=(N_{y^t l})_{xy}$，积分测度现写成 $d\mu(l)$，原量共乘 $y$。令
$$
 \psi=\theta^{-1}\int\frac{u(l)}{1+l}d\mu(l)
      = y^{K/2}(\mathcal P_Q N)_{xy},\qquad
 \|v\|_s^2=\int(1+s/l)|v(l)|^2d\mu(l).
$$
所以 (2) 的两份归一后为
$\|u-f_{X^t}\xi\|_{X^t}^2,\ \|u-f_1\xi\|_1^2$。下文 $u$ 可为任意满足这些能量有限的函数。
取 $s>0$，定义
$$
 g(s)=\frac{s^\theta-1}{s-1},\quad b(s)=\frac{\theta-g(s)}{s-1},
 \quad c(s)=g(s)/\theta,\quad P_0(s)=\theta^2/b(s),\quad B(s)=\theta g(s)/b(s).
$$
连续延拓，$b(s)=\int l\,d\mu(l)/[(s+l)(1+l)^2]>0$。
写 $\phi_s(l)=f_s(l)/(1+l)$。固定 $\psi$ 的受限最优及其非负余差为
$$
 u_s^*=f_s\xi+\frac{\theta\psi-g(s)\xi}{b(s)}\phi_s
       =f_1\xi+\frac{\theta(\psi-\xi)}{b(s)}\phi_s,\qquad
 \mathcal R_s=\|u-u_s^*\|_s^2 .
$$
两个表达式相同，因 $f_s-f_1=-(s-1)\phi_s$。由
$\langle\phi_s,v\rangle_s=\int v/(1+l)\,d\mu$，$\|\phi_s\|_s^2=b(s)$，正交配方给出
$$
 \begin{aligned}
 \|u-f_s\xi\|_s^2&=\mathcal R_s+P_0(s)|\psi-c(s)\xi|^2,\\
 s^\theta|\xi|^2+\|u-f_s\xi\|_s^2
 &=|\xi|^2+B(s)|\xi-\psi|^2+\theta(s-1)|\psi|^2+\mathcal R_s .
 \end{aligned}\tag{3}
$$
这里用 $P_0(s)=B(s)+\theta(s-1)$。在整个正轴
$P_0(s)\asymp1+s,\ c(s)\asymp(1+s)^{-\eta}$，由零端、无穷端及连续性即得。

## 3. 可独立调用的恢复命题

有有限多个指标 $j$、正权 $\sum\pi_j=1$。对每个 $j$ 取参数 $z_j>0,\ r_j,\ e_j$，其条件（下式临时省 $j$）为
$$
 \begin{gathered}
 0\le e\le1+r-c_0,\quad |r|\le C_0,\qquad
 z-r\ge (z+D_0)^t/(1+z)^{t-1},\\
 0<c_0,\quad 0<D_0<1 .
 \end{gathered}\tag{4}
$$
$b_j$ 为任意一致有界的实数，$F_j=\mathrm{diag}(1,b_j)$。另取中心参数 $(Z,R,E)$ 也满足 (4)，$Z$ 在正紧集内，并要求 $e_j=b_j E$。典型选择为 $b_j=(1+r_j)/(1+R)$。以下只用中心与各列的这个关系，而不要求 $\sum\pi_j b_j=1$。

对给定 $X>0$ 定义
$$
 \begin{gathered}
 s_j=\frac{(z_j-r_j)X^t+1+r_j}{1+z_j},\qquad
 Y_j=s_j-\frac{e_j}{1+z_j},\qquad
 d_j=(1+z_j)s_j^\theta-z_j X,\quad d'_j=(1+z_j)Y_j^\theta-z_j X,\\
 v_j=(\xi_j,\psi_j)^{\mathsf T},\qquad
 (\xi_*,\psi_*)^{\mathsf T}=v_*=\sum\pi_j F_j v_j,\qquad
 \Delta=|X-1|/(X+1).
 \end{gathered}
$$
用 $H[v]=v^*Hv$。定义正定阵
$$
 \begin{aligned}
 H_j[v]&=(1+z_j-z_j X)|\xi|^2+(1+z_j)B(Y_j)|\xi-\psi|^2
                 +(1+z_j)\theta(Y_j-1)|\psi|^2\\
        &=d'_j|\xi|^2+(1+z_j)P_0(Y_j)|\psi-c(Y_j)\xi|^2,
 \end{aligned}\tag{5}
$$
$H_*$ 以中心参数同样定义。记
$$
 \mathcal A_*=(1+X)|\xi_*-\psi_*|^2+(1+X^t)\Delta^2|\psi_*|^2 .
$$

**命题。** 若对这个 $X$ 有二维分摊
$$
          \sum_j\pi_j F_j H_j^{-1}F_j
                     \preceq(1+\epsilon\Delta^2)H_*^{-1},
        \qquad 0\le\epsilon\le1, \tag{6}
$$
则有常数 $C_1$ 使
$$
 \begin{aligned}
 &\sum_j\pi_j\Big[z_j\|u_j-f_{X^t}\xi_j\|_{X^t}^2+
             \|u_j-f_1\xi_j\|_1^2+|\xi_j-\xi_*|^2\Big]\\
 &\ \le C_1\left[
       \sum_j\pi_j\{(1+z_j)\mathcal R_{Y_j}+H_j[v_j]\}
         -H_*[v_*]+(1+C_1\epsilon)\mathcal A_*\right].
 \end{aligned}\tag{7}
$$
常数仅依赖 (4)、$K$、$Z$ 的紧集和 $|b_j|$ 的上界。更精确地，左端受控于下述三个非负量之和：
$$
 \sum\pi_j(1+z_j)\mathcal R_{Y_j},\qquad
 \mathcal V=\sum\pi_j H_j[v_j-H_j^{-1}F_j H_* v_*],\qquad
 \mathcal A_* .\tag{8}
$$
因此实际使用时 $\mathcal A_*$ 前系数可换为任意给定正数，只需将 $\epsilon$ 取相应小并调整总常数。(6) 等价于对任意 $v_j$ 有
$\sum\pi_j H_j[v_j]\ge(1+\epsilon\Delta^2)^{-1}H_*[v_*]$，由加权直和上的算子范数及伴随范数相等。

## 4. 证明：统一两端与近中心的升阶抵消

省 $j$。由 (4) 有 $z-r\gtrsim z,\ s\asymp Y$，并且
$$
       d\asymp d'\gtrsim 1+X,\qquad
       0\le J=d+rX-(1+r)\lesssim d\Delta^2 .
 \tag{9}
$$
确实 $d\ge D_0 X$，且由幂平均 $d\ge1+r-rX$，合起来有下界。把
$d$ 写成 $[(1+z)((z-r)/(1+z))^\theta-z]X$ 加上 $s^\theta$ 相比 $((z-r)X^t/(1+z))^\theta$ 的增量乘 $1+z$，$d'$ 中首项相同、增量因凹性至少保留 $(1+r-e)/(1+r)$ 倍。关于 $J$，全轴 $J\lesssim d$，在 $1/2\le X\le2$ 用
$$
 d=X+(1+z)(s-X^t)\,[s,X^t] f,\qquad f(v)=v^\theta
$$
知二阶导一致有界，因 $(1+z)(s-X^t)=(1+r)(1-X^t)$，$s,X^t$ 在正紧集。$d(1)=1,\ d'(1)=-r$（此处撇号仅指微分）。$d'$ 作为去掉 $e$ 份的权，在该紧区的一阶导也一致有界，按相同式在分子另减 $e$ 即可。

中心满足
$$
 H_*[v_*]\asymp (1+X)|\xi_*|^2+(1+X^t)|\psi_*|^2,\qquad
 \Delta^2 H_*[v_*]\lesssim\mathcal A_* .
 \tag{10}
$$
因为中心 $Z$ 有界，$Y_*\asymp1+X^t$，而 $(1+X^t)c(Y_*)^2\lesssim1+X$。
把 (8) 的 $\mathcal V$ 展开再用 (6)，得
$$
 \mathcal V\le\sum\pi_j H_j[v_j]-H_*[v_*]+\epsilon\Delta^2H_*[v_*],\qquad
 \Delta^2\sum\pi_j H_j[v_j]\lesssim\mathcal V+\mathcal A_*.
 \tag{11}
$$
后式也可由平方三角和 (6) 立即得到。

首先对任意 $X$ 有精确式
$$
 \begin{aligned}
 &(z-r)\|u-f_{X^t}\xi\|_{X^t}^2+(1+r)\|u-f_1\xi\|_1^2\\
 &\hspace{12mm}=(1+z)\|u-f_s\xi\|_s^2+J|\xi|^2 .
 \end{aligned}\tag{12}
$$
由积分配方可见。左端控制所需两份能量。

**远离中心。** 在 $X\notin[1/2,2]$，用 $s\asymp Y$ 和
$$
 \|f_s-f_Y\|_Y^2
    =s^\theta-Y^\theta-\theta(s-Y)s^{-\eta}\le s^\theta-Y^\theta
$$
（在 $Y$ 的变分式代入 $f_s$）及 $(1+z)(s^\theta-Y^\theta)=d-d'$，知
$$
 (1+z)\|u-f_s\xi\|_s^2\lesssim
 (1+z)\mathcal R_Y+H_j[v_j] .
$$
由 (9)、(11)、(12) 控制能量。方差用 $|\xi_j|^2\lesssim H_j[v_j]$ 即可。

**近中心。** 在 $1/2\le X\le2$，$s,Y$ 都在正紧集。由 (3) 的第二种受限最优表达式，
$$
 \begin{aligned}
 (1+z)\|u-f_s\xi\|_s^2
 \lesssim (1+z)\mathcal R_Y+(1+z)|\psi-c(s)\xi|^2
                              +\Delta^2|\xi|^2 .
 \end{aligned}\tag{13}
$$
确实 $f_s=f_1+\theta(c(s)-1)\phi_s/b(s)$，而 $\phi_s/b(s)$ 在该紧集关于参数的 $\|\cdot\|_s$ 范数 Lipschitz，因 $\partial_s\phi_s=-\phi_s/(s+l)$，$b$ 离零且导数有界。故用 $Y$ 代 $s$ 只损失
$O((1+z)|Y-s|^2|c(s)-1|^2|\xi|^2)=O(\Delta^2|\xi|^2)$。

只剩 $\xi_j-\xi_*$ 和 $(1+z_j)^{1/2}(\psi_j-c(s_j)\xi_j)$。写
$$
       (\widehat\xi,\widehat\psi)^{\mathsf T}=H_j^{-1}F_j H_*v_* .
$$
由 (5)、$|c(Y)-c(s)|\lesssim(1+z)^{-1}$，把原列换成加帽向量的代价由 $\mathcal V$ 控制。现在
$$
 H_j^{-1}=
 \frac1{d'}\begin{pmatrix}1&c(Y)\\c(Y)&c(Y)^2\end{pmatrix}
 +\frac1{(1+z)P_0(Y)}\begin{pmatrix}0&0\\0&1\end{pmatrix}.
$$
故从 $v_*$ 到
$\widehat\xi-\xi_*,\ (1+z)(\widehat\psi-c(s)\widehat\xi)$
的两个线性映射及其关于 $X$ 的一阶导都一致有界：第二项中
$(1+z)(c(Y)-c(s))$ 及其导数一致有界，因 $Y-s$ 与 $X$ 无关，且 $c$ 有界到二阶导。由
$$
 H_j(1)(1,1)^{\mathsf T}=(1,-\theta e_j)^{\mathsf T}
                          =F_j H_*(1)(1,1)^{\mathsf T}
$$
及 $c(1)=1$，这两个映射在 $X=1,v_*=(1,1)^{\mathsf T}$ 都为零。分解 $v_*=(\xi_*-\psi_*,0)^{\mathsf T}+\psi_*(1,1)^{\mathsf T}$，故两个输出的平方和是 $O(\mathcal A_*)$。合并 (11)–(13) 即证 (8)，从而证 (7)。

## 5. 用法及界限

若各 $N_j$ 可逆，按 (2) 对 (7) 乘回 $y$、在双谱基求和，左侧正好成为
$$
 \sum_j\pi_j\left[z_j K_{X_P}(N_j)+K_{Y_Q}(N_j^*)
                    +\|(N_j-\overline N)Q^{1/2}\|_2^2\right],
 \quad \overline N=\sum\pi_j N_j .
$$
选主式中 $z_j$ 离零且总质量离零的一批列，再取能量受控的一列作正极分解锚，即可按 L13f §4 恢复 $P,Q$ 与弱正槽相位，且此处不必更换右谱基。若要继续控制真实负槽和 $C-Q$，仍须另有相应的负试探稳定性及配方余差。奇异情形需在那些连续量的最终估计处逼近，或如 (2) 之后逐项处理。在 (6) 或单中心 $\mathcal A_*$ 尚未落实的参数范围，不能把这项恢复命题当作下界证明。
