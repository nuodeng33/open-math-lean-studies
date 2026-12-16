# R17：五次谱的三矩夹逼，失配区与非交换代价

本篇只用 [R15](R15-complementary-power-transfer.md) 的矩阵记号，外加正半幂信息。上界应用为 $p=5/2$，不将其伸缩假设移给低指。经典证明及 [check_r17.py](check_r17.py) 整数证书，未 Lean。

## 1. 定理与接口

取 $q=5,\ d=5/2,\ K=4$。记 $H$ 的谱为 $1,r$，$0<r<1$，短行在 $1$ 的谱权为 $w\in(0,1/2]$；记对应的投影为 $P$，比较矩阵为任意有限维 $A\succeq0$，$M_i=PA^iP$ 限制在该行。设
$$
 \begin{gathered}
 D_i=w+(1-w)r^i,\quad
 \Delta_i=\mathcal W_i(A)-\mathcal W_i(H),\qquad
 \mathcal W_i(A)=\operatorname{tr}P A^i(I-P)A^{5-i},\\
 \operatorname{tr} M_5=D_5,\qquad
 \Delta_d\ge0,\qquad \epsilon=D_4^{5/4}-\operatorname{tr} M_4^{5/4}>0 .
 \end{gathered}                                                       \tag{1}
$$
置
$$
 \begin{gathered}
 v=\sqrt r,\quad c=w/[(1-w)v^5],\quad
 p_0=1+v+v^2,\qquad h=3p_0(1+2v+4v^2+2v^3+v^4),\\
 g=5-6v^3-3v^4-6v^5,\quad f=6+3v+6v^2-5v^5,\quad
 B=g-c f,\qquad \tau=\frac{v^2B}{h(c+v^3)} .
 \end{gathered}
$$

**混合引理。** 当 $\tau>0$，
$$
                         \Delta_2+\tau\Delta_1>0 .                    \tag{2}
$$
当 $\tau\le0$ 且 $c\le1$，有 $\Delta_2>0$。这一句由 R15 直接推出：该稿中取 $a=2,b=3$，其分子、分母为 $N_*,D_*$，则
$2[(c+v)D_*-(1+cv)N_*]=-(1-v)^4(1+v)B$，故满足其判据。

**上界应用。** 对 [U63](U63-cancelled-mass-half-power.md) 的严格全局最坏点，取 $p=5/2$，即 $q=5$，令 $H=(C_p(T)C_p(T)^\top)^{1/4}$、$A=(TT^*/\gamma)^{1/4}$，同除以 $H$ 的原最大谱值。由 U63、[L17a §1](L17a-dual-moment-large-spectrum.md)、[U05](U05-cross-gap.md)，有 (1)、两行及总质量配平、$\Delta_d>0,\Delta_1>0$。若 $c\ge1$，由 [U68](U68-five-halves-log-envelope.md) 有 $\Delta_2>0$。若标量压缩列的外积张成二阶实对称阵空间（下称三射线），由 [U04](U04-three-column-curvature.md) 与 [L19](L19-two-channel-support.md) 的恒等式 $\mathcal D_5=2\mathcal W_1+2\mathcal W_2$，有 $\Delta_1+\Delta_2\le0$。于是只余
$$
  \tau>1,\qquad 0<v<2/5,\qquad 0<w<\frac{v^7G}{P_1+v^7G},\quad
  G=g-hv,\quad P_1=h+v^2 f .                                        \tag{3}
$$
确实 $\tau>1$ 等价于 $cP_1<v^2 G$；$G$ 除常数外各次系数均负，$G(2/5)<0$。该余支另由 [R17a](R17a-fifth-long-pole.md) 处理。若仅有两射线，不能径用三射线曲率；(2) 仍适用。

## 2. 两个双切式与平方预算

以下 $\tau>0$，故 $0<v<19/25$（$g$ 严减且 $g(19/25)<0$），$0<c<g/f<1$。记
$$
 \begin{gathered}
 O=1+cv^5,\qquad d_1=1+cv^3,\quad d_2=1+cv,\quad
 d_4=c+v^3,\qquad L=3p_0(1-v)(1-c),\\
 u=(1+v)^3(cv^5+6cv^3+3cv+3v^4+6v^2+1),\\
 m=cv^5+3cv^4+6cv^3+6v^2+3v+1,\\
 I=c(4v^5+12v^4+9v^3-3v^2-9v-3)-3v^5-9v^4-3v^3+9v^2+12v+4,\\
 Q(y)=L+2(1+v)Ly+Iy^2+2(1+v)my^3+vmy^4 .
 \end{gathered}
$$
取 $U=2v^4u/(hO),\ V=v^4m/(hO)$。在 $x=v^2 y^2$、$y\ge0$ 写 $D(x)=(\sqrt x-v)(\sqrt x-1)$。直接按 $\sqrt x$ 展开有
$$
 \Pi(x)=\frac{v^9L}{hO}-\tau D_4 x-D_3x^2+U x^d-D_2x^3+Vx^4
       =\frac{v^7}{hO}D(x)^2 Q(y).                                  \tag{4}
$$
另取 $k=8+v,\ \beta=k(1+v)/(13v^2),\
 \alpha=[1-r+\beta(1-r^d)]/(1-r^2)$，
$$
 \begin{aligned}
 T(y)&=(k-13)(1+(1+v)y)+(kp_0-13v)y^2+k(1+v)(1+v^2)y^3,\\
 \Theta(x)&=x-r-\alpha(x^2-r^2)+\beta(x^d-r^d)
       =\frac{v}{13(1+v^2)}D(x)T(y),\qquad
 \Omega(x)=\tfrac12(1+x^2/D_2).
 \end{aligned}
$$
置
$$
 \begin{gathered}
 \lambda=\frac U{2D_d}=\frac{u}{hv(1+c)},\quad
 \zeta=V+\tau D_1=\frac{5v^4p_0(1-v)(1-c)}{h d_4},\quad
 J=\sqrt{D_2}/D_1\ge1,\qquad
 C=\frac{2\tau^2 D_4}{\zeta}\frac{J^2(1+J^2)}2 .
 \end{gathered}
$$
由 §4 的整数运算，
$$
      C\beta^2<\lambda,\qquad C'=\frac C{1-C\beta^2/\lambda},
      \qquad \Pi(x)\Omega(x)\ge C'\Theta(x)^2\quad(x\ge0).           \tag{5}
$$

## 3. 矩阵传递

沿 [R16 §§3–4](R16-sixth-mixed-moments.md) 的方法，写出变指数所需细节。记 $\mathfrak D_s(Y,X)=\operatorname{tr}(Y^s-X^s-sX^{s-1}(Y-X))$。若 $Y^2\preceq J^2 X^2$，置 $R=Y-X,\ Z=X+tR,\ 0\le t\le1$，则
$$
   \frac{d^2}{dt^2}\operatorname{tr}Z^5
       \le20\operatorname{tr}Z^3 R^2
       \le20J\operatorname{tr}X Z R^2 Z
       \le20J^3\operatorname{tr}X^3 R^2.
$$
第一步用 $\sum_{i=0}^3 x^i y^{3-i}\le2(x^3+y^3)$；第二步用 $Z\preceq JX$ 夹乘 $ZR^2Z$。末步在 $R$ 谱基，记某单位谱向量的谱值 $z$、$X$ 的对应矩 $x_i$。则 $-x_1\le tz\le(J-1)x_1$，二次式 $x_3+2tz x_2+(tz)^2x_1$ 在两端均不超过 $J^2 x_3$，因 $x_1^2\le x_2,\ x_1 x_2\le x_3$。积分得
$\mathfrak D_5(Y,X)\le10J^3\operatorname{tr}X^3R^2$。

取 $X=(M_2/D_2)^{1/2},\ E=M_1-D_1 X,\ F=M_d-D_d X^d,\ G_4=M_4-D_4 X^4,\ s=5/4,\ H_0=\zeta/D_4^{1/4}$。混合能量
$$
 \mathcal E=\lambda\operatorname{tr} M_d^2
     +(H_0/s)\operatorname{tr}M_4^s
     -\operatorname{tr}M_2M_3-\tau\operatorname{tr}M_1M_4
$$
取标量矩为零，因沿参考两点同比伸缩有 $5\mathcal E_*=\int x\Pi'(x)d\nu_*=0$。在 $D_iX^i$ 逐项展开，设 $t_i,e_i$ 为 $X$ 谱值与正交单位谱基，$\nu_i$ 为其对 $A$ 的谱分布，
$$
 \mathcal E=\sum_i t_i^5\int\Pi(x/t_i)d\nu_i
        +\lambda\operatorname{tr}F^2
        +(H_0/s)\mathfrak D_s(M_4,D_4X^4)-\tau\operatorname{tr}E G_4 .
$$
$t_i=0$ 时 $A e_i=0$，可删。取 $Y=X+\tau E/\zeta$，由 $M_1^2\preceq M_2$ 及平方凸性，有 $Y\succeq0,\ Y^2\preceq J^2 X^2$。对 $M_4,D_4^{1/4}Y$ 取迹 Young，减去 $D_4 X^4,D_4^{1/4}X$ 的取等及一次项得
$$
 (H_0/s)\mathfrak D_s(M_4,D_4X^4)-\tau\operatorname{tr}E G_4
 \ge -(\zeta D_4/5)\mathfrak D_5(Y,X)
 \ge -C\operatorname{tr}X^3E^2 ,
$$
用了 $J^3\le J^2(1+J^2)/2$。

对固定 $i$，$\Omega(A/t_i)^{1/2}e_j$ 为正交系。按 (5) 及 Bessel，
$$
 t_i^5\int\Pi(x/t_i)d\nu_i
 \ge C'\sum_j h_{ij}|t_i^{3/2}E_{ji}+\beta F_{ji}|^2,\qquad
 h_{ij}=\frac{2t_i^2}{t_i^2+t_j^2}.
$$
这是因为 $\Theta$ 一次项系数为 1，二阶矩已固定，标量两点处皆零。$h_{ij}+h_{ji}=2$，故 $\lambda\operatorname{tr}F^2$ 可精确写成 $\lambda\sum h_{ij}|F_{ji}|^2$。逐项配方，再按 $i,j$ 配对，以 $(t_i^2-t_j^2)(t_i^3-t_j^3)\ge0$ 得总和不小于 $C\operatorname{tr}X^3 E^2$。因此
$$
 0\le\mathcal E=\Delta_2+\tau\Delta_1-\lambda\Delta_d-H_0\epsilon/s,
$$
证明 (2)，包括零谱和任意有限尺寸。

## 4. 复核 (5)

取
$$
 \begin{aligned}
 A_0&=B^2(d_1^2+d_2 O)d_2,\qquad N=u A_0 O,\\
 D_0&=5\cdot13^2 p_0(1-v)(1-c)d_1^4 u
              -v^2(1+c)(1+v)^2 k^2 A_0 .
 \end{aligned}
$$
代入有 $C=v^5 A_0/[5h p_0(1-v)(1-c)d_1^4]$。故 $D_0>0$ 即第一项所需，且 $C'=13^2 v^5 N/(hO D_0)$。用 (4) 和 $\Theta$ 的分解除去共同正系数及 $D(x)^2$（两节点直接取等），所需恰为
$$
        Q(y)D_0(1+v^2)^2(d_2+Oy^4)-2d_2 N T(y)^2\ge0.
$$

对 $D_0$ 和该多项式，分别取原始 $v,c,y$ 次数为 $(n,j,l)$。置
$$
 v=\frac{19X}{25(1+X)},\qquad
 c=\frac{g}{f}\frac{Y}{1+Y},\qquad
 y=\frac{u_0+u_1 Z}{k_0+k_1 Z},\qquad X,Y>0,\ Z\ge0 .
$$
对 $y$ 用两张图 $(u_0,k_0,u_1,k_1)=(0,1,23,10),(23,10,1,0)$，合起来覆盖 $[0,\infty)$，含公共端点。乘
$[25(1+X)]^{n+5j} f(v)^j(1+Y)^j(k_0+k_1 Z)^l$，它在所需域严格正。逐项二项展开，所有系数均非负，$D_0$ 的全部系数严格正。整数证书重放（Python 3，SymPy，开启断言）：


```text
python3 -IB check_r17.py
D 0 1 1 0 degrees 23 6 all 378 zeros 0
H 0 1 23 10 degrees 39 8 all 6480 zeros 0
H 23 10 1 0 degrees 39 8 all 6480 zeros 9
```
