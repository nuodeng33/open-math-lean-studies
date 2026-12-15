# L08p-a：四次根移除、整数证书和邻近实指数

**命题。** 在 [L08p](L08p-moving-tangent.md) 的单变量检验中，取 $1/4\le a\le1,\ 0\le\sigma\le1,\ r=1/K$。存在绝对常数 $\varepsilon>0$，使 $|K-3|\le\varepsilon$ 时，$S(0)>0$ 且该稿 (2) 严格成立。这里不给 $\varepsilon$ 的数值，对 $K$ 不作整取。证书只证 $K=3$ 的整数多项式正性；其余靠紧性和连续性，并非数值抽样。

## 1. 消去公共零点

先令 $K=3,\ t=4,\ s=\sigma$。用
$$
 \begin{gathered}
 g=1+a+a^2+s a^3,\qquad h=1+ag,\quad D_0=g h,\\
 W=1+2a+3a^2+(3+s)s a^3,\quad U=s(1-s)a^3,\quad
 S_0=D_0-U+W(y^4-1),\\
 P_0=a^2+ay+y^2,\qquad R_0=(a+y)(a^2+y^2).
 \end{gathered}
$$
L08p 的 $S=S_0/D_0,\ R=R_0/(aP_0),\ \rho=U/D_0,\ w=W/D_0,\ z=h/(ag)$。又
$$
 d_r^2=s^2a^3 y/g^2,\qquad d_r D=\frac{s a^2 y^2}{gP_0}.
$$
用 $y^{4/3}\le(y^2+2y)/3$（加权算术几何平均）替换 $N$ 中的 $y^{rt}$，得下界 $N_0$。该替换在 $1$ 保持值和一阶导数。写
$$
 \begin{aligned}
 (1-y)m&=hP_0-gR_0+s a^3y^2,\\
 (1-y)^2 n&=[4D_0-U(y+1)^2+W(y^4-1)]P_0
      -4(g^2+s^2a^3y)R_0+8s a^3g y^2,\\
 P_0 E&=R_0 n+4m^2 .
 \end{aligned}\tag{1}
$$
三式均为整系数多项式整除；下方脚本通过以 $y$ 为主元的长除法并乘回核对。于是
$$
 M=\frac{(1-y)m}{agP_0},\qquad
 N_0=\frac{(1-y)^2n}{4ag^2 P_0}.
$$
置 $\lambda=S^{1/4}>0$。直接约分有
$$
 1+B(S)=\lambda+\frac4{\lambda^2+2\lambda+3}
 =:\mathcal P(\lambda).
$$
当 $n>0$ 时，$N_0 L-M^2$ 除以 $(1-y)^2$ 后严格正，等价于
$$
        \mathcal P(\lambda)>\frac{gE}{h n} .
 \tag{2}
$$
确实将 $R+M^2/N_0$ 除以 $z$，由 (1) 恰得右端；已消去 $(1-y)^2$ 的式子在 $y=1$ 同样成立。这也会给 $L>0$，故由 $N\ge N_0$ 可传回原检验。

## 2. 不平方不等式，用共轭根读符号

置 $A=h n,\ B_0=g E$，并令
$$
 c_3=A,\quad c_2=2A-B_0,\quad c_1=3A-2B_0,\quad c_0=4A-3B_0,\qquad
 C(v)=c_3 v^3+c_2 v^2+c_1 v+c_0 .
$$
在实轴 $C(v)=A(v^2+2v+3)(\mathcal P(v)-B_0/A)$。函数 $\mathcal P$ 在整个实轴严格递增，因为
$$
 \mathcal P'(v)=1-\frac{8(v+1)}{((v+1)^2+2)^2}>0 ;
$$
右端被减项在 $v+1=\sqrt{2/3}$ 取最大 $\frac98\sqrt{2/3}<1$。记
$$
 \begin{aligned}
 V_0&=(2c_0c_2-c_1^2)D_0-c_3^2 S_0,\\
 V_1&=c_0^2 D_0+(c_2^2-2c_3c_1)S_0,\qquad
 V_*=S_0 V_0^2-D_0 V_1^2 .
 \end{aligned}
$$
则
$$
 C(\lambda)C(-\lambda)|C(i\lambda)|^2
 =\frac{V_1^2-S V_0^2}{D_0^2}=-\frac{V_*}{D_0^3}.
$$
例如 $C(\lambda)C(-\lambda)=(V_1+\lambda^2V_0)/D_0$。若 $V_*>0$，两实根处多项式值必严格异号。由 $\mathcal P$ 严增，必是 $C(\lambda)>0$，正好给出 (2)。没有从平方直接推回未经检查的方向。

## 3. 整数重放和四个端点

在本目录运行 [check_l08p.py](check_l08p.py)：

    python3 -I check_l08p.py

仅用 Python 标准库。对每一多项式 $H(a,s,y)$，取其关于 $a,s$ 的实际次数 $d_a,d_s$，以
$$
 [4(1+X)]^{d_a}(1+Z)^{d_s}
   H\!\left(\frac{1+4X}{4(1+X)},\,\frac{Z}{1+Z},\,y\right)
$$
的系数为证。二项式定理逐元展开；$X,Z,y\ge0$ 时每个非零系数严格正。脚本还检查 $X,Z,y$ 的零次及最高次的全部角系数均正，所以 $X,Z$ 趋无穷对应的 $a=1$、$s=1$ 也在内。结果为

    n degrees (6, 2, 4) positive 105 min 912
    S degrees (7, 2, 4) positive 48 min 313
    tail degrees (15, 4, 0) positive 80 min 3950827
    resultant degrees (49, 18, 28) positive 27550 min 5367066059521256861990912

其中 S 指 $S_0$，tail 指 $h^3 W-g^5$，resultant 指 $V_*$。故 $n,S_0,V_*$ 在所有有限 $y\ge0$ 上（含零）严格正；$y=1$ 已于 (1) 精确除去公共零点。无穷端
$$
 \lim_{y\to\infty}N_0/y^4=W/(4ag^2)>0,\qquad
 \lim_{y\to\infty} L/y=z w^{1/4}-1/a>0 ,
$$
末项四次幂比较正是 $h^3 W-g^5>0$。又 $M=O(1+y)$。因此 L08p (2) 的两个归一化比值在无穷端也严格正。

最后按 L08p §5，令 $K$ 在 $3$ 的邻域内实变，$r=1/K$。$y=1$ 恒有 $N=N'=M=0$；在 $y/(1+y)\in[0,1]$ 紧化后，$S(0)$ 和那两个归一化比值在所有参数上联合连续。由刚证的严格正性和紧性，存在一个包含 $3$ 的闭非退化邻域仍满足检验。本结论只解决该标量输入；对真实表的应用和范围见 [L08p-b](L08pb-signed-stability.md)。
