# R17a：四次极点的开平方变量，排除上界五次谱的三射线

**范围。** 对 $p=5/2$，固定任意两个有限输出维数上限，允许任意有限列数与相容列宽的复矩阵原上界问题，严格全局最坏点中，标量列外积不可能张成实二阶对称阵空间。此结论不把一般两射线算作已排除，亦不作用于下界 $p=5/3$。经典推导和 [check_r17a.py](check_r17a.py) 整数证书，未 Lean。

## 1. 完整的剩余域

采用 [R17 §1](R17-fifth-mixed-moments.md) 的归一化，$q=5$，参考谱为 $1,r$，$v=\sqrt r$。若有三射线，R17 (3) 给出
$$
  0<v<2/5,\qquad G>0,\quad 0<w<v^7G/(P_1+v^7G).
$$
这里 $G=g-hv,\ P_1=h+v^2 f$ 用该稿记号。置
$$
 t=v^{1/3},\qquad l=t^4,\quad j=rz,\qquad
 T_0=r^4,\quad L=l^4,\quad J=j^4,\qquad
 O=(1-T_0)(1-Lz^4),\quad W=(1-z^4)(L-T_0).
$$
可以取
$$
             0<t<37/50,\qquad 49/50<z<1,\qquad w=W/O .              \tag{1}
$$
确实 $(37/50)^3>2/5$，$W/O$ 随 $z$ 严降，在 $1$ 处取零，在 $49/50$ 处严格大于所需上界。最后一句清正分母即
$$
 (50^4-49^4)(L-T_0)(P_1+v^7G)
          -v^7G(1-T_0)(50^4-49^4 L)>0,
$$
是 §4 的 cap。两个端点均不需取等。

## 2. 长行伸缩与双切

以下用**长行**，最大谱权 $1-w$，记其矩 $D_i=1-w+wr^i,\ A_i=O D_i$。换行不改变 $\Delta_i$。记 $x=y^2$ 是原谱值，$y\ge0$。取
$$
 m=(1-L)(L-T_0),\qquad n=(1-J)(T_0-J),\qquad
 Q_a(y)=y^6+a y^4+a^2 y^2+a^3,\qquad
 F(y)=\frac{y^8}{Q_l(y)}+\frac n m\,\frac{y^8}{Q_j(y)} .
$$
这是一个长行可用凸势 $\mathcal V$ 对参考分布 $\nu_*=(1-w)\delta_1+w\delta_r$ 的一阶变分（写成 $F(\sqrt x)$）。具体按 [U57 §2](U57-paired-Schur-potentials.md) 及 [R16a §2](R16a-sixth-long-pole.md) 的同一积分恒等式，此处所有极点指数改为 4。由 (1)，$L+J=1+T_0-D_4+D_4 LJ/T_0$，且 $0<J<T_0<L<1$。取 $1+\xi=LJ/T_0\in(0,1)$，
$$
 k_\nu(u)=\int\frac{x^4}{u+x^4}d\nu(x),\qquad
 \mathcal V(\nu)=C\int_0^\infty u^{1/4}
        [\xi k_\nu(u)-\log(1+\xi k_\nu(u))]du.
$$
$k_*/(1+\xi k_*)=(D_4 u+T_0)/[(u+L)(u+J)]$ 对 $L,J$ 的正留数比为 $1:n/m$。各极点 $a^4$ 的变分给公共正系数乘 $x^4(x-a)/(x^4-a^4)=y^8/Q_a(y)$；$C>0$ 取使首极系数为 1。该势对分布凸、对谱值五次齐次。固定参数时积分在两端为 $O(u^{1/4})$ 和 $O(u^{-7/4})$，零谱允许。由极大点的真行伸缩、行质量配平和对角 Jensen，任取长行单位正交基，$A$ 在各向量上的谱分布 $\nu_i$ 满足 $\sum_i\mathcal V(\nu_i)\le\mathcal V(\nu_*)$；这里用的正是 U57 的 $s=5/4$。

置
$$
 \begin{gathered}
 h_*(y)=A_3 y^4+A_2 y^6,\qquad
 H_0=2(1-v)^3(1+v)(2v^2+v+2)(A_3-v A_2)>0,\\
 Y_0(f)=(1-v^5)[f'(1)+f'(v)/v^4]-10[f(1)-f(v)],\qquad
 \lambda=vY_0(F)/H_0,\quad p_0=10(1-v^5),\\
 \beta=\{\lambda[h_*'(1)-h_*'(v)/v^4]-F'(1)+F'(v)/v^4\}/p_0,\qquad
 \alpha=[\lambda h_*'(1)-F'(1)]/5-2\beta,\\
 e=\lambda h_*(1)-F(1)-\alpha-\beta .
 \end{gathered}                                                       \tag{2}
$$
导数均是 $y$ 导数。上式中 $A_3-v A_2=O(1-v)(1-w-wv^5)>0$。$Y_0$ 消去 $1,y^5,y^{10}$，且 $Y_0(h_*)=H_0/v$。故
$$
       \Pi(y)=F(y)+e+\alpha y^5+\beta y^{10}-\lambda h_*(y)
$$
在 $v,1$ 处皆有双零。§4 给出
$$
            \lambda,\alpha,\beta,e>0,\qquad \Pi(y)\ge0\quad(y\ge0),   \tag{3}
$$
除两正节点外严格。

## 3. 矩阵结论

以后 $m_i=\int x^i\,d\nu(x)$。置
$$
 \mathcal E(\nu)=\mathcal V(\nu)
    +\alpha m_{5/2}^2/(2D_{5/2})+\beta m_5-\lambda O m_2m_3 .
$$
它在 $\nu_*$ 的变分加常数即 $\Pi(\sqrt x)$。沿 $x$ 同比伸缩，$5\mathcal E_*=\tfrac12\int\sqrt x\,\Pi'(\sqrt x)d\nu_*=0$。固定 $m_2=D_2$ 后，$\mathcal E$ 对分布凸，由 (3) 及切平面 $\mathcal E(\nu)\ge\int\Pi(\sqrt x)d\nu(x)\ge0$。齐次性恢复任意有限谱分布，全零直接取等。取长行 $P_L A^2 P_L$ 的单位正交谱基，则 $m_2m_3$ 按基求和正好给 $\operatorname{tr}P_L A^2 P_L A^3$，$m_{5/2}^2$ 的和不超过 $\operatorname{tr}(P_L A^{5/2} P_L)^2$。与 §2 及行质量配平合用，
$$
  0\le\sum_i\mathcal E(\nu_i)
        \le\lambda O\Delta_2-\alpha\Delta_{5/2}/(2D_{5/2}).
$$
因此由 [U63](U63-cancelled-mass-half-power.md) 的 $\Delta_{5/2}>0$ 得 $\Delta_2>0$，与 R17 §1 的三射线必要条件 $\Delta_2+\Delta_1\le0,\ \Delta_1>0$ 冲突。长行这一步本身只用 (1) 和基础极值条件，没有用三射线曲率。

## 4. 精确证书

令 $Q=Q_l Q_j$，则 $F(y)=y^8(mQ_j+nQ_l)/(m Q)$。脚本同乘 $\mathrm{Den}=m Q(1)^2Q(v)^2$，得 $a,b,c,d$ 分别对应 $F(1),F'(1),F(v),F'(v)/v^4$。记 $Y=\mathrm{Den}\,Y_0(F)$；令 $E,A,B$ 对应 $e,\alpha,\beta$ 同乘 $p_0 H_0\mathrm{Den}$ 后的整式。整式长除法的四项余数全为零，
$$
 p_0 H_0\mathrm{Den}\,Q(y)\Pi(y)
       =(y-v)^2(y-1)^2\sum_{i=0}^{18} U_i y^i .
$$
对 cap、$Y,E,A,B$ 以及所有 $U_i$，各自取出最大公共因子 $t^k$，剩余双次数为 $n_1,n_2$。代入
$$
      t=\frac{37X}{50(1+X)},\qquad
      z=\frac{49+50Y'}{50(1+Y')},\qquad X,Y'>0
$$
后乘正因子 $[50(1+X)]^{n_1}[50(1+Y')]^{n_2}$，所有系数均为正整数。算法同 R16a §4，Python 3 + SymPy 在整数环重放，开启断言，输出标签、$k,n_1,n_2$ 及严格正系数个数：


```text
python3 -IB check_r17a.py
cap 16 66 0 67
Y 73 113 17 2052
E 88 158 21 3498
A 76 170 21 3762
B 76 156 21 3454
Q0 112 158 24 3975
Q1 109 161 24 4050
Q2 106 164 24 4125
Q3 103 167 24 4200
Q4 100 168 24 4225
Q5 97 169 24 4250
Q6 94 170 24 4275
Q7 91 171 24 4300
Q8 88 172 24 4325
Q9 85 173 24 4350
Q10 82 174 24 4375
Q11 79 174 24 4375
Q12 76 174 24 4375
Q13 76 171 23 4128
Q14 76 168 23 4056
Q15 76 165 22 3818
Q16 76 162 22 3749
Q17 76 159 21 3520
Q18 76 156 21 3454
```
