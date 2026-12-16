# R16：六次谱的混合矩，非交换 Taylor 与配对 Bessel

本篇把 [R15](R15-complementary-power-transfer.md) 六次谱的失衡权阈值进一步降低，关键是用 $\Delta_1$ 的一部分吸收混合矩，不将不同压缩假设为可交换。经典证明及 [整数证书](check_r16.py)，未 Lean。只针对三射线严格全局最坏点。

## 1. 结论及原问题的接口

沿用 R15 的矩阵条件，$q=6,\ d=3,\ K=5,\ a=2,\ b=4$。参照 $H$ 谱为 $1,r$，$0<r<1$，短行最大谱权为 $w\in(0,1/2]$。记
$$
 c=\frac{w}{(1-w)r^3},\quad D_j=w+(1-w)r^j,\quad
 M_j=P A^j P\big|_{\operatorname{ran}P},\quad
 \Delta_j=\operatorname{tr}P A^j(I-P)A^{6-j}
           -\operatorname{tr}P H^j(I-P)H^{6-j}.
$$
假设 $A\succeq0$ 满足
$$
 \operatorname{tr}M_6=D_6,\qquad
 \Delta_3\ge0,\qquad \epsilon=D_5^{6/5}-\operatorname{tr}M_5^{6/5}>0.
 \tag{1}
$$
写
$$
 \begin{gathered}
 h=1+r,\quad g=3-4r^2-4r^3,\quad f=4+4r-3r^3,\quad B=g-c f,\\
 d_0=2h(1+3r+r^2),\qquad
 \tau=\frac{rB}{d_0(c+r^2)},\qquad
 R=\frac{2(1+r+3r^2+r^3+r^4)}{3+8r+13r^2+8r^3+3r^4}.
 \end{gathered}
$$

**混合引理。** 若 $\tau>0$，则 $\Delta_2+\tau\Delta_1>0$。

**应用。** 三条独立标量列外积的严格全局最坏点有 $\Delta_1>0$，由 [L19](L19-two-channel-support.md) 在 $q=6,a=2$ 的双切得 $\Delta_2+R\Delta_1\le0$。其中 $R=\alpha/\beta$ 可直接将该稿 (1) 在 $(1,r)$ 的值与 $r$ 导数联立消元得到。故在 (1) 下，$0<\tau\le R$ 全部排除。若 $\tau\le0$ 且 $c\le1$，即 R15 (1) 的 $m\ge\Gamma$，同样排除；这一等价可从 §2 的双切看出：$B=0$ 对应 R15 最高指数 $K$ 的五项双切式，随 $c$ 增加 $m$ 严增、$B$ 严减（或直接代入 R15 的 $N,D$）。若 $c\ge1$，行及总质量配平时由 [U64 §§1–3](U64-cubic-row-transfer.md) 直接得 $\Delta_2\ge0$。

因此对上界 $p=12/5$，由 [U63](U63-cancelled-mass-half-power.md) 与 [L17a §1](L17a-dual-moment-large-spectrum.md) 已有 (1)，只可能剩下
$$
               \tau>R,\qquad r<1/2,\qquad c<9r/4 .                 \tag{2}
$$
这里 $r$ 是标量 $H=(C_p(T)C_p(T)^\top)^{1/5}$ 的实际谱比。后两条件由第一条得出：清正分母后 $\tau>R$ 即 $cP_1(r)+rP_0(r)<0$，其中
$$
 \begin{aligned}
 P_1&=4+32r+88r^2+156r^3+147r^4+64r^5-7r^6-20r^7-9r^8,\\
 P_0&=-9-20r-7r^2+64r^3+147r^4+156r^5+88r^6+32r^7+4r^8.
 \end{aligned}
$$
在 $0<r<1$，$P_1>0,\ 9P_1+4P_0>0$（负高次项由较低次正项吸收），$P_0$ 仅一次变号且 $P_0(1/2)>0$。下界 $p=12/7$ 只有另证半幂输入 $\Delta_3\ge0$ 的子域才可如此使用；不把上侧伸缩结论移入下侧。一般两列不在应用范围内。

## 2. 五次多项式与常数

以下取 $\tau>0$。则 $B>0,\ 0<r<7/10$，且 $0<c<g/f<1$。记
$$
 O=1+cr^3,\quad d_1=1+cr^2,\quad d_2=1+cr,\quad d_3=1+c,\quad d_5=c+r^2.
$$
有 $D_i=r^i d_i/O$（$1\le i\le3$），$D_5=r^3 d_5/O$。再记
$$
 \begin{aligned}
 \ell&=2(1-r^2)(1-c),\quad m=1+4r+cr^2(4+r),\\
 u&=1+4r+13r^2+8r^3+4r^4+c(4r+8r^2+13r^3+4r^4+r^5),\\
 L&=r^3\ell/(O d_0),\quad V=r^2m/(O d_0),\quad U=r^2 u/(O d_0).
 \end{aligned}
$$
双切多项式为
$$
 \Pi(x)=(x-r)^2(x-1)^2(L+Vx)
       =r^2 L-\tau D_5 x-D_4 x^2+U x^3-D_2 x^4+V x^5 .
 \tag{3}
$$
由 $L=(rD_2-D_4)/(h^2+r),\ V=(L+D_2)/(2h)$，再取一次、三次项直接展开即可核验。

令
$$
 \begin{gathered}
 \beta=\frac2{3r},\quad s_0=\frac1{3h},\quad
 \Theta(x)=(x-r)(x-1)(\beta x-s_0),\quad
 \Omega(x)=\frac12(1+x^2/D_2),\\
 \lambda=\frac{U}{2D_3},\quad \zeta=V+\tau D_1,\quad
 C=\frac{5\tau^2 D_5}{2\zeta}\left(\frac{D_2}{D_1^2}\right)^2 .
 \end{gathered}
$$
$\Theta$ 的一次系数为 $\beta r+s_0h=1$。§5 将证明
$$
 C\beta^2<\lambda,\qquad C'=\frac C{1-C\beta^2/\lambda},\qquad
 \Pi(x)\ge C'\frac{\Theta(x)^2}{\Omega(x)}\quad(x\ge0).             \tag{4}
$$

## 3. 混合项的矩阵代价

对 $p>1$ 及正半定的 $Y,X$ 记
$\mathfrak D_p(Y,X)=\operatorname{tr}(Y^p-X^p-pX^{p-1}(Y-X))$。
先证一个矩阵 Taylor 界：若 $Y^2\preceq J^2 X^2,\ J\ge1$，则
$$
 \mathfrak D_6(Y,X)\le15 J^4\operatorname{tr}X^4(Y-X)^2.             \tag{5}
$$
记 $T=Y-X,\ Z=X+tT,\ 0\le t\le1$，由平方凸性 $Z^2\preceq J^2 X^2$。在 $Z$ 谱基按
$\sum_{j=0}^4 x^j y^{4-j}\le 5(x^4+y^4)/2$，
$$
 \frac{d^2}{dt^2}\operatorname{tr}Z^6
 \le30\operatorname{tr}Z^4 T^2
 \le30J^2\operatorname{tr}X^2 Z T^2 Z .
$$
最后一步仅夹乘一次平方界。展开末迹为
$\operatorname{tr}(X^4 T^2+2t X^3 T^3+t^2 X^2 T^4)$。
在 $T$ 谱基取一单位向量本征值 $z$，记 $x_i$ 是相应 $X^i$ 对角元，$-x_1\le tz\le(J-1)x_1$（由 $0\preceq Z\preceq J X$）。凸二次式 $x_4+2(tz)x_3+(tz)^2x_2$ 在负端点至多 $x_4$，正端点至多 $J^2 x_4$，因为 $x_1 x_2\le x_3,\ x_1 x_3\le x_4$。乘 $z^2$ 求和并积分即得 (5)。不需要 $X,Y$ 对易或可逆。

设 $X=(M_2/D_2)^{1/2}$，其谱为 $t_i$，对应单位谱向量 $e_i$，在这些向量上 $A$ 的谱分布记作 $\nu_i$。可去掉 $t_i=0$ 项，因为 $A e_i=0$。设
$$
 E=M_1-D_1 X,\qquad F=M_3-D_3 X^3,\qquad G=M_5-D_5 X^5,
 \qquad H_0=\zeta/D_5^{1/5},\quad s=6/5 .
$$
混合矩函数
$$
 \mathcal E=\lambda\operatorname{tr}M_3^2
      +\frac{H_0}s\operatorname{tr} M_5^s
      -\operatorname{tr}M_2M_4-\tau\operatorname{tr}M_1M_5
$$
在标量 $D_j$ 上等于零：沿谱同比伸缩求导为 $\int x\Pi'(x)\,d\nu_*=6\mathcal E_*=0$，$\nu_*=w\delta_1+(1-w)\delta_r$。在 $D_jX^j$ 上也等于零。逐项展开，利用 (3)、$M_2=D_2 X^2$，得
$$
 \mathcal E=\sum_i t_i^6\int \Pi(x/t_i)\,d\nu_i
     +\lambda\operatorname{tr}F^2
     +\frac{H_0}s\mathfrak D_s(M_5,D_5 X^5)-\tau\operatorname{tr}E G . \tag{6}
$$
这里能量的精确一阶项为 $\Pi$，并非把 $M_1,M_5$ 各自对角化。

取 $Y=X+(\tau/\zeta)E$，它是 $X$ 与 $M_1/D_1$ 的凸组合。由 $M_1^2\preceq M_2$，有 $Y^2\preceq J^2 X^2$，$J=\sqrt{D_2}/D_1\ge1$。迹 Young 不等式 $\operatorname{tr}MN\le \operatorname{tr}M^s/s+\operatorname{tr}N^6/6$（$M,N\succeq0$）用于 $M=M_5,N=D_5^{1/5}Y$，在 $M=D_5X^5,N=D_5^{1/5}X$ 减去取等式，扣掉两项一阶导即得
$$
 \frac{H_0}s\mathfrak D_s(M_5,D_5 X^5)-\tau\operatorname{tr}E G
 \ge-\frac{\zeta D_5}6\mathfrak D_6(Y,X)
 \ge-C\operatorname{tr}X^4E^2 .                                  \tag{7}
$$

## 4. 逐行成对投影

固定 $i$。$\Omega(A/t_i)$ 在短行的压缩为 $\frac12(I+X^2/t_i^2)$。因此 $\Omega(A/t_i)^{1/2}e_j$ 彼此正交，模方为 $(t_i^2+t_j^2)/(2t_i^2)$。将 $\Omega(A/t_i)^{-1/2}\Theta(A/t_i)e_i$ 向这些方向投影，(4) 与 Bessel 给
$$
 t_i^6\int\Pi(x/t_i)\,d\nu_i
 \ \ge\ C'\sum_j h_{ij}|t_i^2 E_{ji}+\beta F_{ji}|^2,\qquad
             h_{ij}=\frac{2t_i^2}{t_i^2+t_j^2}.
$$
确实 $t_i^3\Theta(A/t_i)e_i$ 在短行的分量恰是 $t_i^2 E e_i+\beta F e_i$，因为一次系数为 1、二阶矩已固定、两节点消去标量项。用 $h_{ij}+h_{ji}=2$ 和 $F=F^*$ 可将 $\lambda\operatorname{tr} F^2$ 精确写为 $\lambda\sum_{ij}h_{ij}|F_{ji}|^2$。配方得
$$
 \sum_i t_i^6\int\Pi(x/t_i)\,d\nu_i +\lambda\operatorname{tr}F^2
 \ge C\sum_{ij} h_{ij}t_i^4 |E_{ji}|^2
 \ge C\operatorname{tr}X^4 E^2 ,
$$
第一步因 $C=C'\lambda/(\lambda+C'\beta^2)$，末步按 $i,j$ 配对，增量系数为 $(t_i^2-t_j^2)^2$。结合 (6)–(7)，
$$
 0\le\mathcal E=\Delta_2+\tau\Delta_1-\lambda\Delta_3-H_0\epsilon/s,
$$
末等式用 $\operatorname{tr}M_6=D_6$。这证明混合引理。

## 5. (4) 的整数验算

记
$$
 \begin{aligned}
 N&=45u B^2 d_2^2 O^3,\\
 D&=18u(m d_5+B d_1)d_1^4-40r^2 d_3 B^2 d_2^2 O^2,\\
 A_0&=9D h^2\ell-2N,\qquad A_1=9D h^2m+8hN,\\
 A_2&=9D O\ell-8N d_2,\qquad A_3=9D O m .
 \end{aligned}
$$
代 §2 的原式，先得 $C=5r^3B^2d_2^2 O^2/[2d_0(m d_5+B d_1)d_1^4]$，故有 $D>0\iff C\beta^2<\lambda$，此时 $C'=r^3 N/(O d_0 D)$。将 (4) 的标量不等式消去 $(x-r)^2(x-1)^2$，取 $x=ry$，乘正因子后即
$$
 d_2(A_0+A_1 y)+h^2 y^2(A_2+A_3y)\ge0.
$$
故只需
$$
             D>0,\quad A_0>0,\quad 4d_2 A_1 A_3-h^2A_2^2>0 .
$$
后者保证抽去常数后的二次式正定。三多项式用相同代换
$r=7X/(10+10X),\ c=(g/f)Y/(1+Y)$，$X,Y>0$。对双次数 $(n,z)$ 的多项式乘
$(10+10X)^{n+3z} f(r)^z(1+Y)^z$，所得各系数均为正整数。该因子在所需参数域严格正。由 [check_r16.py](check_r16.py) 用 Python 3 和 SymPy 整数多项式直接重放：

```text
python3 -IB check_r16.py
D: bidegree (18,7), 320 strictly positive coefficients
A0: bidegree (22,8), 423 strictly positive coefficients
det: bidegree (48,18), 1957 strictly positive coefficients
```
