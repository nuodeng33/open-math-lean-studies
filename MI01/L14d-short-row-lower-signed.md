# L14d：极短行、原表近正交且长行梯度非负的真下界

**定理。** 固定任意 $3/2\le p<2$。存在仅依赖 $p$ 的 $\varepsilon>0$，
使任意相容有限复矩形块组成的两块行、任意有限多块列的 $T$ 满足下述命题。
记 $C_{\rm orig}=(\|T_{ij}\|_p)$、$V=J_p(C_{\rm orig})$，交换行使原表第一行较长。
若原表两行均非零，且
$$
 \frac{\|(C_{\rm orig})_2\|_2}{\|(C_{\rm orig})_1\|_2}\le\varepsilon,\qquad
 \frac{\langle(C_{\rm orig})_1,(C_{\rm orig})_2\rangle}
      {\|(C_{\rm orig})_1\|_2\|(C_{\rm orig})_2\|_2}\le\varepsilon,\qquad
                      V_{1j}\ge0\quad\text{对所有 }j ,
$$
则 $\boxed{\ \|T\|_p\ge\|C_{\rm orig}\|_p\ }$。
**不限制下行负槽的个数、负质量的临界系数、列宽、列斜率与秩。**
零行或余弦为零时直接逐行用正阵 Schatten $p/2$ 反三角。

结合 [L13ld](L13ld-absolute-exponent-window.md)，存在某个绝对 $p_*<2$，
对每个固定 $p\in[p_*,2)$，只要长行梯度逐项非负，原表充分近正交
就有真下界，**该角宽不再依赖行比**。
但仍未在这里处理长行含负槽的一般极短行分支；
上述小角是**原表**的小余弦，不是只要求梯度余弦小。
不声称解决一般角、全部符号或 MI-01 全题。
经典推导，依赖 L14c 所引外部迹定理；未 Lean，不作首创判断。

## 1. 实际表的重标度

反设有两项标量比值均趋零的严格违例序列，余弦取正。用
[L14](L14-short-row-stieltjes.md)、[L14a](L14a-harmonic-main-form.md)、
[L14b](L14b-dyadic-phase-anchor.md)、[L14c](L14c-two-scale-remainder.md)
的 $K,t,q,\eta$ 等记号。按齐次性归一至
$$
 M=(VV^\top)^{1/K}=(C_{\rm orig}C_{\rm orig}^\top)^{1/(t+1)}
        =\begin{pmatrix}1&d c m\\d c m&c\end{pmatrix},
 \quad m=c^{K/2},\quad z=c^t,\qquad V=\binom{a^\top}{m b^\top} .
$$
于是 $c,d\to0$，均为正。确实，归一前使原表行长为 $1,r$、余弦为 $w$，
则两谱值为 $1+o(1),\ r^2(1+o(1))$，首谱向量短分量为 $O(rw)$。
取 $1/(t+1)$ 次幂后，长、短对角为 $1+o(1),\ r^{2/(t+1)}(1+o(1))$，
交叉元为 $rw(1+o(1))$，故 $d\sim w$。
按 L14c (2) 又有
$$
 \|a\|_2^2=1+O(d^2 z),\quad \|b\|_2^2=1+O(d^2),\quad
 a^\top b=d\xi h,\quad h=cG(c),\quad \xi=1+O(d^2 z).
$$
原表 $C_{\rm orig}=MV$ 的两行是 $a_i+d z b_i$ 和 $cm(b_i+d a_i)$。
因 $a_i\ge0$，负槽只可能在下行，且 $|b_i|\le d a_i$ 在其上成立。
在 $a_i b_i\ne0$ 的混合列记
$$
 \rho_i=\frac{a_i |b_i|}{d\xi},\quad r_i=\frac{|b_i|}{d a_i},
 \quad s_i=\frac{a_i}{d|b_i|},\qquad
 s_i r_i=d^{-2},\quad
 \rho_i s_i=a_i^2/(d^2\xi),\quad \rho_i r_i=b_i^2/(d^2\xi).
$$
写 $+$、$-$ 分别为混合正、负列，$n_0=\sum_-\rho_i$，则
$\sum_+\rho_i=n_0+h$，$n_0\le\|a\|_2^2/\xi=1+o(1)$。

若沿子列 $n_0\to0$，则 [L08m](L08m-subcritical-cancellation.md) 适用：
该文行比 $\sim m$，梯度余弦 $\sim d c$，$n_-=n_0/h$，
故 $m^{2/K}(1+n_-)\to0$，其第三项恰为一。
以下可设 $n_0\ge\kappa>0$ 固定，隐常数允许依赖 $K,\kappa$；
这只用于排除违反序列，不预设定理中的质量下限。

## 2. 标量分额与真实主槽

正号梯度槽取单位 Schatten $q$ 对偶支撑，负槽任意，梯度为零的槽忽略。
将**上行形状**除以 $m$ 后记为 $A_i$，下行形状记为 $B_i$，
两行测试阵为 $U=[a_i A_i;b_i B_i]$（逐列堆叠）。
按 [L13](L13-signed-near-orthogonal.md) §1 的带符号配对，因 $m^q=z$，只需
$$
 \min_{B_i,\ i\in-}
 \Big\{F(U)-\sum_i[(a_i^2+d z a_i b_i)F(A_i)
                         +(b_i^2+d a_i b_i)F(B_i)]\Big\}\le0 .
                                                               \tag{1}
$$
先取极小点，再固定 $R=(UU^*)^{1/K}=
\left(\begin{smallmatrix}P&d C\\d C^*&Q\end{smallmatrix}\right)$。
如 L13 (3)，只需使
$$
 \Psi=\frac{1}{d^2\xi}\left\{
 \frac{\operatorname{tr}R^t}t
  +\eta\sum_i[(a_i^2+d z a_i b_i)F(A_i)+(b_i^2+d a_i b_i)F(B_i)]
  -\operatorname{tr}R UU^*\right\}\ \ge 0 .                    \tag{2}
$$
固定 $R$ 后在负槽上是凹极大，真极大值不小于任意试探的分额平均。
负权为零也成立。先按 $P,Q\succ0$ 作估计，文末说明逼近。

取稍后固定的 $0<\omega<1$。各正列用
$$
       \lambda_i=\min(1,\omega r_i),\quad
       w_i=\rho_i\lambda_i,\quad v_i=\rho_i(1-\lambda_i).
$$
称 $w_i$ 为保留份、$v_i$ 为配平份。记
$$
 p_0=\sum_+ w_i,\qquad n=p_0-h=n_0-\sum_+v_i,\qquad
 \tau=\sum_-\rho_i r_i/n_0.
$$
因 $\sum_+\rho_i/r_i\le\|a\|_2^2/\xi\le2$，
$r_i<\kappa/4$ 的总正质量至多 $\kappa/2$。
故 $p_0\ge\omega\kappa^2/8$，固定 $\omega$ 后取 $c$ 足够小即 $n>0$。
Cauchy 给 $1\ge\tau\ge n_0\xi/\|a\|_2^2$。
因 $\sum w_i/s_i\le\|b\|_2^2/\xi$，以 $w_i=p_0\pi_i$ 代入得 L14a (1)，
其扰动为 $o(1)$。L14a §4 的两下界可用 $\kappa/2$；**(4)、(8)–(9)
及 L14b 的常数不依赖 $\omega$**。

以下补零至同一方阶。用各列右酉，保留份下行主槽为 $Y+\Delta_i\succeq0$，
上行弱槽记 $N_i$；配平份上行主槽为 $X+H_i\succeq0$，
下行弱槽记 $B_i'$。这里 $X=P^{K/2},Y=Q^{K/2}$。
同一列两份可各用自己的右酉，因 (2) 中每列形状同时右乘酉不改变值；
两种表示下 $K_X(A_i)$ 和 $K_Y(B_i)$ 均不变。
负列上行主槽也写 $X+H_i\succeq0$。
在**每个**负列上用相同的两种下行试探，
以 $n/n_0$ 取 L14a (3) 的 $D^*$，以 $(\sum v_i)/n_0$ 取 L14a (7) 的 $N_0$。
因此两份中 $r_i$ 的带权均值都是 $\tau$，无需负列等斜率。
L14a §4 选择的上行酉和相应主槽右酉仍允许上述各规范。

## 3. 展开和可支付的余量

按 L14c (1) 写 $\Omega$。展开 (2) 的迹幂项，扣除 $\Omega/\xi$ 后，
留下
$\mathcal L(C)-[D_X F(X)+D_Y F(Y)]/t$，
以及每个混合列的
$$
 \rho_i\Big\{s_i K_X(A_i)+r_i K_Y(B_i)
 +\operatorname{sgn}(b_i)[\eta(zF(A_i)+F(B_i))
                     -2\operatorname{Re\,tr} C^* A_i B_i^*]\Big\}.
                                                               \tag{3}
$$
纯轴只留下非负 $K$ 项。由 L14a (2)、(7) 定义 $E=E_0+E_{\rm pair}$，
其中 (7) 放入配平下槽 $B_i'$ 及质量 $v_i$，并将该式中的 $r_i$ 取作
**实际值的一半**，留出另一半。令
$$
 \mathcal P=\sum_+\rho_i r_i b_Y(Y+\Delta_i)
   +\sum_{v_i>0} v_i s_i b_X(X+H_i)
   +\sum_-\rho_i s_i b_X(X+H_i),\qquad A=E+\mathcal P .
$$
因主槽为正半定，(3) 的主槽 $K$ 项除分给 $E$ 的部分外
至少控制固定倍 $\mathcal P$。负列的 $-\eta z b_X(X+H_i)$ 至多损失
$O(z d^2)\mathcal P$，因在其上 $s_i\ge d^{-2}$；正列对应一阶余差均非负。
此外 $\Omega/\xi\ge -O(d^{2/t})E$，由 L14b、L14c。
故对固定 $c_*>0$，$d$ 足够小时，
$$
                   \Psi\ge c_* A-2\mathcal R_1-2\mathcal R_2    \tag{4}
$$
只须估计两类绝对误差：
$$
 \begin{aligned}
 \mathcal R_1&=\sum_+ w_i
               |\langle C^*N_i-J_q(Y),\Delta_i\rangle|,\\
 \mathcal R_2&=\sum_{\rm upper} u_i
               |\langle C Z_i-zJ_q(X), H_i\rangle|.
 \end{aligned}
$$
第二和里的上行主槽在正配平份取 $u_i=v_i,\ Z_i=B_i'$；
负列取 $u_i=\rho_i$ 再按两试探的概率分额，$Z_i=D^*$ 或 $N_0$。
这里 $c_*$ 与 $\omega$ 无关。各内积是实 Hilbert–Schmidt 配对。
这些剩余由 $DF= q J_q$、$\eta q=2$ 逐项得出，未将真梯度换成绝对值。

## 4. 上行主槽的误差

在第二和的份额上均有 $s_i\ge\omega/d^2$。由 L14a (8) 及定义，
$$
     \sum u_i b_Y(Z_i)\lesssim E,\quad
     \sum u_i b_X(X+H_i)\le(d^2/\omega)\mathcal P,\qquad
     \sum u_i=O(1).
$$
先将 $CZ_i-zJ_q(X)$ 写成三项
$$
 CY-zJ_q(X),\qquad (C-mQ)(Z_i-Y),\qquad mQ(Z_i-Y).
$$
首项按 L14b (7) 的和为
$O_\omega(d+d^{2/q})A$；第二项按 L14b (2) 及
$1/t+2/q=1$ 的 Schatten Hölder 为
$O_\omega(d^{2/q-(t-2)/t})A=O_\omega(d^{1/t})A$。
第三项用二次权 Cauchy，第一因子 $\|Q^{1/2}(Z_i-Y)\|_2$，
第二因子由 L14b §1 的换权满足
$$
 \|Q^{1/2}H_i\|_2\lesssim b_X(X+H_i)^{1/2}
                   + E^{1/(2t)} b_X(X+H_i)^{1/q}.
$$
故 $\mathcal R_2\lesssim_\omega d^{1/t}A$。

## 5. 下行主槽的误差

按 L14b 的 $I,II$，在 $I$ 写 $N_i=(X+U_i)O_i$，在 $II$ 另取
$O_i=I,\ U_i=N_i-X,\ \Phi_i=0$。
记 $G_i=b_X(X+U_i),\ D_i'=b_Y(Y+\Delta_i)$。
用 L14a (4)、L14b (1)，后者在 $II$ 上有 $s_i<\gamma z$，得到
$$
 \begin{aligned}
 &\sum w_i s_i G_i+\sum w_i\Phi_i\lesssim E,\qquad
 \sum w_i r_i D_i'\le\mathcal P,\qquad
 \sum w_i D_i'\le\omega\mathcal P,\\
 &\sum w_i s_i\lesssim d^{-2},\qquad \sum w_i=O(1).
 \end{aligned}                                                \tag{5}
$$
倒数第三个小量恰因 $\lambda_i\le\omega r_i$ 且 $\mathcal P$ 留有全正质量。
置 $L=C^*X-J_q(Y)$，分解
$$
 C^*N_i-J_q(Y)=L O_i+J_q(Y)(O_i-I)+(C-mQ)^*U_i O_i+mQ U_i O_i.
$$
首项用 L14b (3) 于 $\Delta_i O_i^*$，右二次权由 L14b (8) 支付：
$\|O_i^* QO_i-Q\|_t^t\lesssim\Phi_i$，故与 $\Delta_i$ 的配对绝对值至多
$$
 C\sqrt E\,[(D_i')^{1/2}+
                      (E+\Phi_i)^{1/(2t)}(D_i')^{1/q}].
$$
第二项直接以 $Y^{q/2}$ 分给相位，其余给 $\Delta_i$，
至多 $C\sqrt{\Phi_i D_i'}$。由 (5)，两项的总和为
$O(\omega^{1/q})A$，常数不依赖 $\omega$。

第三项按 Hölder 及 L14b (2)，总和至多
$$
 C d^{-(t-2)/t} E^{1/t}
       \sum w_i G_i^{1/q}(D_i')^{1/q}
 \lesssim d^{1/t}A ,
$$
因为 $s_i r_i=d^{-2}$。第四项按 L14b §1，
$\|Q^{1/2}U_i\|_2\lesssim G_i^{1/2}+ E^{1/(2t)}G_i^{1/q}$。
配对另一因子不超过 $C(D_i')^{1/2}$，其中 $O_i$ 为右酉。
用 (5) 再由 $s_i r_i=d^{-2}$，
$$
 \begin{aligned}
 \sum w_i G_i^{1/2}(D_i')^{1/2}&\lesssim d\sqrt{E\mathcal P},\\
 \sum w_i G_i^{1/q}(D_i')^{1/2}
     &\lesssim d E^{1/q}\mathcal P^{1/2}
                    \left(\sum w_i s_i\right)^{1/(2t)}
       \lesssim d^{1-1/t} E^{1/q}\mathcal P^{1/2}.
 \end{aligned}
$$
第二行用 $1/(2t)=1/2-1/q$。故
$\mathcal R_1\lesssim(\omega^{1/q}+d^{1/t})A$。
先固定 $\omega$ 足够小，再取 $d,c$ 足够小，(4) 即得 $\Psi\ge0$。

## 6. 回到原表

上述是给定 $P,Q,C$ 的比较，除选定真实鞍点外不要求近似阵也是鞍点。
若 $R$ 奇异或 $P,Q$ 非正定，可对其两个对角块同时加 $\epsilon I$。
对正定近似，给定的正形状不变，负形状的试探一致有界：
$N_0=J_p(C^*X)$ 连续，(3) 所用 $D$ 由 L14a (3) 的
$1-\tau'\ge\delta_0$ 和严格凹性连续。各规范酉阵在固定维数可取收敛子列；
或直接使用 (2) 关于负形状的上确界。传回极限，真鞍点仍给 $\Psi\ge0$。
于是 (1) 和带符号 Young 配对给出真下界，排除违反序列。
没有变更输入的块数，也不使用至多三列的外部分类。
