# R16a：六次谱小权的长行极点，补齐上界三射线

**定理。** 对 $p=12/5$，固定任意两个有限输出维数上限、允许任意有限列数与相容列宽的原上界问题，任何严格全局最坏点中，标量压缩表各列的外积不可能张成二阶实对称阵空间。投影、块和输入均可取复数，标量表用各块范数。结论是**排除严格最坏点的三射线**，一般两射线仍另议，不是此指数的完整上界定理，也不对下界 $p=12/7$ 作同样宣称。经典推导与 [check_r16a.py](check_r16a.py) 整数证书，未 Lean。

## 1. 谱变量与覆盖域

反设有三条独立的标量列外积。采用 [R16](R16-sixth-mixed-moments.md) 的 $q=6$、$H=(C_p(T)C_p(T)^\top)^{1/5}$、$A=(TT^*/\gamma)^{1/5}$，同除以标量端最大谱值后，$H$ 谱为 $1,r$，$0<r<1$。较短行在 $1$ 处标量谱权为 $w\in(0,1/2]$。$\mathcal W_j$ 及差 $\Delta_j$ 沿用 R15，换行不变。由 R16 §1 只余 $\tau>R$；按该稿末两多项式置 $P=P_1(r),\ G=-P_0(r)$。于是
$$
 0<r<1/2,\quad P,G>0,\quad
      w<\frac{r^4G}{P+r^4G}.                                      \tag{1}
$$

后文改用**长行**，记其谱矩 $D_j=1-w+wr^j$，行投影记 $P_L$。取
$$
 v=r^{1/4},\quad l=v^3,\quad T_0=r^5,\quad L=l^5,\quad
 j=rz,\quad J=j^5,\qquad
 O=(1-T_0)(1-L z^5),\quad W=(1-z^5)(L-T_0).
$$
可以选到
$$
                  0<v<17/20,\quad 3/5<z<1,\qquad w=W/O .           \tag{2}
$$
确实 $v^4<1/2<(17/20)^4$，$W/O$ 随 $z$ 严降，在 $1$ 处为零，在 $3/5$ 处严格大于 (1) 的上界。最后一式清正分母为
$$
 (5^5-3^5)(L-T_0)(P+r^4G)-r^4G(1-T_0)(5^5-3^5 L)>0 ,
$$
是 §4 的单变量证书 cap。这一步不用把 (1) 放宽为 $c<9r/4$ 后再选极点。

## 2. 长行可用变分

记 $Q_y(x)=\sum_{i=0}^4 y^{4-i}x^i$。取
$$
 m=(1-L)(L-T_0),\qquad n=(1-J)(T_0-J),\qquad
 F(x)=\frac{x^5}{Q_l(x)}+\frac n m\frac{x^5}{Q_j(x)} .
$$
它是长行一个可用凸势 $\mathcal V$ 在参考分布 $\nu_*=(1-w)\delta_1+w\delta_r$ 的变分；这里只用 [R13 §1](R13-long-row-short-spectrum.md) 的积分恒等式，不用其极限估计或参数限制 (2)–(5)。具体地，(2) 等价于
$$
 L+J=1+T_0-D_5 + D_5\,LJ/T_0,\qquad
 T_0<L<1,\qquad 0<J<T_0.
$$
取真实行伸缩参数 $1+\xi=LJ/T_0\in(0,1)$。设 $k_\nu(u)=\int x^5/(u+x^5)d\nu(x)$，
$$
 \mathcal V(\nu)=C\int_0^\infty u^{1/5}
       [\xi k_\nu(u)-\log(1+\xi k_\nu(u))]\,du .
$$
正常数 $C$ 可取使一阶变分为 $F$。确实 $k_*/(1+\xi k_*)=(D_5 u+T_0)/[(u+L)(u+J)]$，正留数比为 $1:n/m$。各极点 $y^5$ 贡献正公共系数乘 $x^5(x-y)/(x^5-y^5)=x^5/Q_y(x)$。由固定输出下极值的真伸缩不等式、行质量配平、行压缩的迹对数及对角 Jensen，在长行任意正交单位基下取 $A$ 的各谱分布 $\nu_i$，即有
$\sum_i\mathcal V(\nu_i)\le\mathcal V(\nu_*)$，详见 [U57 §2](U57-paired-Schur-potentials.md)，所用指数是 $s=6/5$。谱值同时缩放时 $\mathcal V$ 六次齐次，零谱允许；积分在零端 $O(u^{1/5})$，无穷端 $O(u^{-9/5})$，参考分布上的同比伸缩导数亦可积。

## 3. 两点双切和整体传递

令 $A_i=O D_i=O-W(1-r^i)$，$h(x)=A_4x^2+A_2x^4$。构造
$$
          \Pi(x)=F(x)+e+\alpha x^3+\beta x^6-\lambda h(x) .
$$
以下公式中的 $P$ 只表示 (1) 的多项式。写
$$
 \begin{aligned}
 H_0&=2(1-r)^3(1+r)(A_4-rA_2)>0,\qquad p_0=6(1-r^3),\\
 Y_0&=(1-r^3)(F'(1)+F'(r)/r^2)-6(F(1)-F(r)),\qquad
 \lambda=rY_0/H_0,\\
 \beta&=\{\lambda[h'(1)-h'(r)/r^2]-F'(1)+F'(r)/r^2\}/p_0,\\
 \alpha&=(\lambda h'(1)-F'(1))/3-2\beta,\qquad
 e=\lambda h(1)-F(1)-\alpha-\beta .
 \end{aligned}                                                     \tag{3}
$$
首行的正号由 $A_4-rA_2=O(1-r)(1-w-wr^3)>0$。对任意 $u$，用 $Y_0(u)$ 表示第二行把 $F$ 换成 $u$。它消去 $1,x^3,x^6$，而 $Y_0(h)=H_0/r$。故 (3) 确实令 $\Pi(1)=\Pi'(1)=\Pi(r)=\Pi'(r)=0$。§4 的代数验算给
$$
       \alpha,\beta,e,\lambda>0,\qquad \Pi(x)\ge0\quad(x\ge0) ,      \tag{4}
$$
后一个式除两节点外严格。

以 $m_i=\int x^i\,d\nu$ 记矩，令
$$
 \mathcal E=\mathcal V+\frac{\alpha}{2D_3}m_3^2+\beta m_6
                         -\lambda O m_2m_4 .
$$
在 $\nu_*$ 处变分加常数即 $\Pi$。沿谱同比伸缩求导得 $6\mathcal E_*=\int x\Pi'(x)d\nu_*=0$。固定 $m_2=D_2$ 后能量关于概率权凸，故由变分下界与 (4)，$\mathcal E\ge0$。按齐次性恢复一般谱分布，包含全零。取 $P_L A^2 P_L$ 的谱基，$m_2m_4$ 之和正好是 $\operatorname{tr}P_L A^2 P_L A^4$，$m_3^2$ 之和至多 $\operatorname{tr}(P_L A^3 P_L)^2$。长行六阶矩配平，故
$$
               0\le \sum_i\mathcal E(\nu_i)
                       \le\lambda O\Delta_2-\frac{\alpha}{2D_3}\Delta_3 .
$$
上侧由 [U63](U63-cancelled-mass-half-power.md) 有 $\Delta_3\ge0$。而 [U04](U04-three-column-curvature.md)、[U05](U05-cross-gap.md) 的三射线曲率与严格交叉差，按 [L19](L19-two-channel-support.md) 在 $q=6,a=2$ 的双正系数支撑给 $\Delta_2<0$，矛盾。

## 4. 整数证书

令 $Q=Q_l Q_j$，$F=g/(mQ)$，$g=x^5(m Q_j+n Q_l)$。令 $\mathrm{Den}=m Q(1)^2Q(r)^2>0$。脚本先计算 $a_0,b_0,c_0,d_0$，即 $F(1),F'(1),F(r),F'(r)/r^2$ 同乘 $\mathrm{Den}$ 后的多项式；再计算
$$
 Y=\mathrm{Den}\,Y_0,\quad Z=rY,\qquad
 (E,A,B)=p_0 H_0\mathrm{Den}\,(e,\alpha,\beta).
$$
对以下恒等式做四次精确整式除法（余数全零）：
$$
 p_0 H_0\mathrm{Den}\,Q(x)\Pi(x)=(x-1)^2(x-r)^2\sum_{i=0}^{10} U_i x^i .
$$
需证为正的多项式共 17 个：cap，$Y,E,A,B$，所有 $U_i$ 除 $i=8$，及 $U_8+U_7,\ U_8+U_9$。后两项足够：$0\le x\le1$ 时 $U_7+xU_8\ge0$；$x\ge1$ 时 $U_8+xU_9>0$，故不要求 $U_8$ 自身同号。

每个多项式先除去最大公共 $v^k$，剩余双次数 $(n_1,n_2)$。取
$$
 v=\frac{17X}{20(1+X)},\qquad z=\frac{3+5Y'}{5(1+Y')},\qquad X,Y'>0,
$$
恰覆盖 (2) 的两条开区间。乘正的 $[20(1+X)]^{n_1}[5(1+Y')]^{n_2}$ 后逐项检查所有系数严格正。$X$ 方向的三角形加法把第 $i$ 项乘 $(1+X)^{n_1-i}$，$Y'$ 方向按二项式直接卷积。整数环仅用 Python 3 与 SymPy；重放命令 `python3 -IB check_r16a.py`（开启断言）。输出依次为编号、$k,n_1,n_2$ 及严格正系数个数：

```text
cap 15 68 0 69
Y 67 97 22 2254
E 79 137 27 3864
A 71 145 27 4088
B 71 136 27 3836
Q0 99 137 31 4416
Q1 95 141 31 4544
Q2 91 144 31 4640
Q3 87 145 31 4672
Q4 83 146 31 4704
Q5 79 147 31 4736
Q6 75 148 31 4768
Q7 71 148 30 4619
Q9 71 140 28 4089
Q10 71 136 27 3836
Q8+7 71 148 30 4619
Q8+9 71 144 29 4350
```
