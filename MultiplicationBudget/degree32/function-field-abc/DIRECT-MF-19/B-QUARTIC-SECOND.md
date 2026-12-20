# B 图二重根的两支加权展开

沿[可变尺度页](B-QUARTIC-VARIABLE.md) (1)–(2)，取有界实目标列，
\(T\to\infty,\ 0<\delta=|H|T^4=O(1)\)。沿用其 \(p,m,w,u,\chi\)，特别是
\(m=-4(m_q-yx^2D_q/32)/(HT^2)\)。
假定 m 有正下界，且
\[
    w\ne0,\qquad w\to0,\qquad u=o(|w|),\qquad T\delta |w|^5\to\infty . \tag{1}
\]
**结论。** 列上充分靠后的每个目标均有至少两个有序实 B 真逆，
且在 B 真像内部。这里 \(u/w^2\) 可以无界。
若 \(U\) 的所有极限均非零，下文得到正则实逆。
本页不预先限制 \(p,m\) 的绝对比值。

令
\[
 \lambda=\max(|w|,\sqrt{|u|}),\qquad K=w/\lambda,\quad U=u/\lambda^2.
\]
有 \(\lambda\to0,\ T\delta\lambda^5\to\infty\)。
各参数可先取收敛子列。若极限 \(K^2>4mU\)，
直接用可变尺度页 (3)，因为 \(T\delta\lambda^3\to\infty\)。
故只需处理极限 \(U>0\)。
以下除非说明取极限，近似公式均代入**当前**的 \(p,m,K,U\)。

## 1. 误差比二阶更小

用[小层页](B-QUARTIC-SMALL.md)的 (5) 和全部形状坐标，
即 \(P=M+N,\ Q=D(P-2N)+V\)，要求 \(PQ+\beta D=Y/T^8\bmod E\)。
仍写 \(D_0=t^2+dt+e_0\)，D 的第三余类为 \(\chi h\)。
现在置
\[
 \begin{gathered}
 j=\lambda^{1/12},\quad k=(T\delta\lambda^5)^{-1/12},\quad l=\delta^{1/12},
 \quad\epsilon=T^{-1/12}=j^5 k l,\quad \chi=h_0\epsilon^{63} l^{12},\\
 \widehat F_1=\epsilon^{33}/\lambda,\qquad
 \widehat F_2=\epsilon^{42}/\lambda^2,\qquad
 \mathcal E=\lambda^2 k^{12}=o(\lambda^2),\quad
        \widehat F_1\widehat F_2/\chi=\mathcal E/h_0,
 \qquad h_0=-\operatorname{sgn}(H)/2 .
 \end{gathered}
\]
这两个横向因子替代小层页所有 \(F_i\)，包括原七次关系的交叉修正。
沿用该页 §2 的行除数，仍取相同的 \(\lambda\) 幂。

**精确比较。** 在任何有界形状参数集上，除后方程满足以下估计，
包括任意固定阶数的形状导数。

1. 第 0、3 余类的形状方程，与完全去掉第 1、2 余类、在乘积中也只保留
   第 0 乘第 0 和第 0 与第 3 交叉得到的式子，只差 \(O(\mathcal E)\)。
   右端的第 0、3 余类在相同误差内可以用
   \(t^8,\ \chi(3t^6+pt^5+mt^4+\lambda Kt^3+\lambda^2 Ut^2)\)
   代入再除。尤其 \(R_{7},R_3\) 等低标签在这个界内，无须另设趋零速度。
2. 第 1、2 余类的首式仍为小层页 §3 的两组独立线性系统。
   这次右端在第 5、4 行分别为 \(2\psi_{11},2\psi_{20}\)，均可非零。
   不要求 \(\psi_{11}\to0\)。两组解的乘积进入第 3 余类时已有
   \(\mathcal E\) 因子。

[程序](b_quartic_second.py)以非负系数多项式控制每一项。
具体地，将 \(z^4=t-a_e\epsilon^6z^2-b_e\epsilon^9z-c_e\epsilon^{12}\)
中的三个负系数都以正单位代替，保留其 \(\epsilon\) 幂。
各未知量在有界集上只计其单项支集。
对目标取可变尺度页 §2 的全部因子。第 3 余类只把 \(S/T^4\)
的三个指定首项与 \(t^4\) 的交叉作为主项，其它平方根项逐项计入误差。
余式第 3 余类的额外三项界分别为
\(O(|\chi|\epsilon^{12}),O(\epsilon^{75}),O(\epsilon^{87})\)，
按二次、一次、常数排列。

源的误差取所有两个非零余类的乘积，以及第 3 余类斜率修正和第 0 余类的乘积。
对第 0、3 余类在每行除数外再除 \(\mathcal E\)，程序检查
\(j,k,l\) 三指数均非负。横向方程则检查两个非零余类的乘积在行除后
均含 j 正次幂；横向与第 0 余类的乘积里 \(\widehat F_i\) 完全约去，
可直接用小层页的首式。都是有限项，所以估计在 l 趋零时仍然一致。

## 2. 保留两种 d 的标量函数

令
\[
 P_*=t^3+a t^2+b t+c,\qquad Q_*=[t^8/P_*]_+,\qquad
       q_0=[t^0]Q_*,\quad \beta_*=-[t^2](P_* Q_*).
\]
小层页 (6) 此处 \(V_*=0\) 在极限成立。
取 \(\nu=Q_{30}=0\) 对应的首式解
\[
          a_*=K/m,\qquad b_*=U/m,\qquad c_*=0 .
\]
本页的 \(b_*\) 仅在此后表示 \(U/m\)，没有再用 (1) 的物理七次标签。
在极限 \(b_*>0\)，小层页两组横向矩阵均可逆。
另有两个不同的 d 根，记作
\[
       d_i^2+p d_i-2m=0,\qquad r_i=m/d_i,\qquad i=+,-,\quad d_+>0>d_- .
\]
由小层页 §3–4 的非零主元，两支各可保留第三余类的最后常数行，
用其余行解出 \(\nu\) 附近的所有变量。第一组横向解这次可非零，
但 §1 保证首式先解第 0、3 余类再解横向即可，故主元均有效。
将最后一行除后左减右记为 \(F_i(\nu)\)。

当 \(\lambda=0\)，极限函数正是
\[
           -\nu^2(\nu^2-K\nu+mU)/m^3.
\]
在一个小固定闭区间上严格凹且两端为负，
由二阶导数收敛，实际 \(F_i\) 也有这两项性质。
故只须有一个 \(F_i(0)>0\)。

下面计算该值。§1 的误差在解其余行后仍为 \(O(\mathcal E)\)：
在紧邻域内，所解方程组有一致有界的局部逆导数，
把误差作为右端位移即可。因此计算到 \(o(\lambda^2)\)
可以全程使用 §1 的第 0、3 余类比较式。

## 3. 两个二阶系数

在比较式中第 0 余类给
\[
 P_0=t^3+\lambda a t^2+\lambda^2 bt+\lambda^3c,\quad
 Q_0=[t^8/P_0]_+,\quad
 \beta=\lambda^6\beta_*,\quad
 W_0=[Q_0/D_0]_+,\quad q=\lambda a+d/2.
\]
这些是首一除法。令 P 的第 3 余类为 \(\chi(ht+r)\)。
由最高行 \(h=1\)，Q 的第 3 余类为
\(\chi L_3,\ L_3=W_0+(t+r-2q)D_0\)。
精确读出
\[
   2r-2\lambda a-d=p,\qquad dr-2d\lambda a-\lambda^2a^2=m,\qquad
                    [t^0]L_3=\lambda\nu .
\]
末式对 \(e_0\) 的主元为 \(d+r-\lambda a\)。
当 \(\nu=0\)，其余四行正是下式三次至常数项减去 \(K,U,0,0\)
\[
 \begin{aligned}
 \mathcal R={}&P_*\left\{(m+\lambda ad+\lambda^2(2a^2-b))t+
        \lambda(r-d-3\lambda a)t^2+2\lambda^2 t^3\right\}\\
 &+\lambda(r+\lambda t)Q_*+\lambda^2\beta_* .                       \tag{2}
 \end{aligned}
\]
确实在 \(P_0 L_3+(t+r)Q_0+\beta\) 中将 t 换为 \(\lambda t\)
再除 \(\lambda^4\) 即得。

写 \(a=a_*+\lambda A_1+O(\lambda^2)\)，b、c 同样用 \(B_1,C_1\)。
在 (2) 三次、二次、一次行，主元均为 m，所以
\[
       (A_1,B_1,C_1)=-\frac1m
        \left.([t^3],[t^2],[t])[\lambda]\mathcal R
                  \right|_{a_*,b_*,0,d_i,r_i}.
\]
这里先按独立 \(a,b,c,d,r\) 取 (2) 的一次系数，
再代入。因为 \(\lambda=0\) 的三行不读 d、r，
两者的一阶变化不进入上式。
令 \(Q_{\rm lim}=q_0(a_*,b_*,0)=-a_*(a_*^2-b_*)(a_*^2-3b_*)\)。
这是用**当前** \(K,U,m\) 计算的量。
常数行即 \(\lambda r q_0+\lambda^2\beta_*\)，故实际值满足
\[
 \begin{split}
 F_i(0)&=\lambda r_i Q_{\rm lim}
       +\lambda^2\{D_i+O(|Q_{\rm lim}|)\}+o(\lambda^2),\\
 D_i&=\left.\left(\beta_*+
       r_i\nabla q_0\cdot(A_1,B_1,C_1)\right)\right|_{a_*,b_*,0}.
 \end{split}                                                         \tag{3}
\]
括号内的 \(O(|Q_{\rm lim}|)\) 来自 \(r-r_i=O(\lambda)\)。
程序由首一除法和 (2) 直接检查
\[
 \begin{array}{c|c}
 b_*=a_*^2   &D_i=3a_*^6(1-r_i/d_i)\\
 b_*=a_*^2/3 &D_i=a_*^6(5+61 r_i/d_i)/27 .
 \end{array}                                                         \tag{4}
\]
全部展开在各极限形状的小邻域内对当前参数一致。
特别是未要求 \(K,U,m,p\) 到极限的误差比 \(\lambda\) 小。

## 4. 加权消去漂移

若 \(Q_{\rm lim}\) 趋于非零值，\(r_+,r_-\) 异号，
所以 (3) 已给出一个正值。
若 \(K\to0\)，则 \(U\to1\)，有 \(|Q_{\rm lim}|\asymp |K|\)。
此时 \(\lambda |K|=|w|\)，而 \(\lambda^2=|u|=o(|w|)\)，
故仍可用一阶项。

剩下两类极限正是 (4)，且 \(a_*\) 的极限非零。
对**当前**的两个根取权重
\[
       \phi_+=\frac{-r_-}{r_+-r_-},\qquad
       \phi_-=\frac{ r_+}{r_+-r_-}.
\]
两者正、和为一，且
\[
     \sum_i\phi_i r_i=0,\qquad
     \sum_i\phi_i r_i/d_i=-m/(d_+d_-)=1/2 .
\]
所以 (3) 的一阶项在加权后严格相消，即使它在任一支上单独看都可能远大于
\(\lambda^2\)。由连续性和 (4)，\(\lambda^{-2}\sum_i\phi_i F_i(0)\)
的极限依次为
\[
               \tfrac32 a_*^6,\qquad \tfrac{71}{54}a_*^6
\]
的极限，两者严格正。故至少一支 \(F_i(0)>0\)，
由严格凹性给出两个不同的简单实根。
这里的加权只用于证明至少一个实际分支有正值，两个分支的解没有混用。

回到原门，第四门主元除 \(\chi\) 后趋于 1，
因为 \(h\to1,\ \widehat F_1\widehat F_2/\chi\to0\)。
行变换、增加 Q 和尺度变量都按小层页可逆回读。
对所处理的 \(U>0\) 情形得到真正的有序正则逆，
且按收敛子列反证即可取本页开头的量词。

在本目录运行 `python -B b_quartic_second.py`，依赖 Python、SymPy、
[小层程序](b_quartic_small.py)与[可变尺度程序](b_quartic_variable.py)。
这是经典证明和有理检验，未做端到端 Lean。
