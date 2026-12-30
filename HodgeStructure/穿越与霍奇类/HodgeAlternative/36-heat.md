# 原始有理曲线的两点对应在三与七处遗漏的极化

取复射影 $K3^{[2]}$ 型四维簇 X，记 $C=c_2(X)/3$。本篇比较一种由有理曲线扫出拉格朗日曲面的构造与直接在目标上取曲面的构造。以下 GW 总指**亏格零、原始曲线类、两枚标记点的约化对应**。不将这个对应的像等同于所用曲线簇的全部子族给出的像。

写 H 为本原丰沛类，$t=Q(H)>0$ 为其半平方，可除度为 $\gamma\in\{1,2\}$。二次交型下 $h=H/\gamma$ 对应一枚原始曲线类 $\beta$。记
$$
 d=(\beta,\beta)=2t/\gamma^2,\qquad V_H=5H^2-t C .
$$
设 $(X,H)$ 在该极化分支上很一般。

**结论。** 对任意整四次上同调类 z，若 $\mathrm{GW}_\beta(z)$ 是霍奇类，则它是 $V_H$ 的有理倍数，写为 $c(z)V_H$。有
$$
\begin{array}{c|c}
                  t\bmod3=2 & c(z)\in9\mathbb Z_{(3)}\\
                  t\bmod7\in\{3,5,6\} & c(z)\in7\mathbb Z_{(7)}
\end{array}                                                        \tag{1}
$$
两个界的指数在全部相应极化中分别可取到。这里允许输入 z 本身不为霍奇类，只要求输出满足上述条件。结论未对一般曲面循环提出同样的整除要求。

## 一　用已知的约化对应公式

用 [Oberdieck–Shen–Yin 式 (8)、命题 1.2、定理 2.4](https://arxiv.org/pdf/1805.07001#page=13)。该对应由在第一个标记点拉回、在第二个标记点推前给出，交换两点知其自伴。在四次部分，非零特征空间为 $h\,h^\perp$ 和 $\mathbb Q V_H$，后一特征值为
$$
 \lambda_2=d\,g_\beta,\qquad
              g=\left(-\frac{12}5\wp-E_2\right)\frac{\Theta^2}{\Delta}.
$$
因 X 的有理除子格由 H 生成，$h\,h^\perp$ 没有非零有理霍奇类。两特征值不同，特征投影保持霍奇型。由 Fujiki 公式 $(V_H,V_H)=192t^2$，故
$$
               c(z)=d\,g_\beta\frac{\int_X z V_H}{192 t^2}.
                                                                    \tag{2}
$$
注意 $C$ 为整类。也可先在希尔伯特平方由[第 54 份](../HodgeTwo/54-half-square.md)的有序吹起计算，$q^*C=8P-E^2$，再用二次覆盖的度二及 $3C$ 整，由互素得到 C 整，随后沿形变平移。

## 二　热算子只需两个变量

沿[同文第 2.1 节](https://arxiv.org/pdf/1805.07001#page=9)，变量约定为 $y=-e^{2\pi iz}$，置
$$
 F=\Theta^2,\qquad G=12\wp F,\qquad A=F/\Delta,\qquad
 E=E_2,\qquad D=q\,d/dq,\qquad
 L=D-\tfrac14(y\,d/dy)^2 .
$$
取 Fourier 指标 $q^i y^j$，相应 L 的特征值为 $w=i-j^2/4$。取 $\beta$ 的系数即取 $w=d/2=t/\gamma^2$。下文的模三和模七都允许二的幂为分母。

有
$$
           LF=-\frac{G+5EF}{24},\qquad
           LG=-\frac{5E_4F+EG}{24}.                                \tag{3}
$$
给出正规化的核对。对权 k、指数一的弱 Jacobi 形式，用 [Wang–Williams 第 4 节 (ii)](https://math.berkeley.edu/~btw/weak_jacobi.pdf#page=9) 的 Serre 导子 $L-(2k-1)E/24$，得到同指数且权增二的形式。按[弱 Jacobi 形式分解式 (4.25)](https://arxiv.org/pdf/1208.4074#page=29)，权零和二的这两个目标空间分别由 G 和 $E_4F$ 张成。取 q 的常数项 $F_0=y+2+y^{-1}$、$G_0=y-10+y^{-1}$ 即定出 (3) 的系数。

令 $Y=(L+E)A$。由 $D\Delta=E\Delta$、(3) 及 [Ramanujan 微分公式](https://www.math.tugraz.at/~grabner/Publications/Kaneko.pdf#page=4) $12DE=E^2-E_4$，可得
$$
       g=\frac{24}5Y,\qquad LA=Y-EA,\qquad
                 LY=-\frac{5}{16}(DE)A-\frac54 E Y .              \tag{4}
$$
例如 $G/\Delta=-24Y-5EA$，将它代入 (3) 第二式即可验证。A 和 Y 在三、七处均整，因为 $\Theta^2/\Delta$ 的乘积展开整，而 Y 的定义只引入二的幂的分母。

## 三　三处

写 $E=1-24S$，其中 $S=\sum_{m\ge1}\sigma_1(m)q^m$。从 (4) 有
$$
 (L+5/4)Y=\frac{15}2\big((DS)A+4S Y\big)
           =\frac{15}2\big((L+1)(SA)+3S Y-24 S^2 A\big).
$$
若 $w\equiv-1\bmod3$，则右端相应系数被九整除，左端的 $w+5/4$ 为三处单位。故 Y 的这个系数被九整除，$g_\beta$ 被二十七整除。式 (2) 中 $192$ 恰含一枚三，得 (1) 第一行。

## 四　七处

令 $x=E_4$。模七下 $E_6=1$ 且 $E=E_8=x^2$，由 Eisenstein 级数的系数 $-504, -24, 480$ 和 $d^7\equiv d\bmod7$ 即知前两个同余，$E_8=E_4^2$ 来自八权模形式空间一维。故由 (4) 及 $3D E_4=E E_4-E_6$，
$$
        D x=(x^3-1)/3,\qquad
        LA=Y-x^2A,\qquad
        LY=3x(x^3-1)A+4x^2Y.
$$
反复作用 L 时，系数只含 q，不含 y，故按 $L(PA)=(DP)A+P LA$ 计算即可。结果如下，各行均在模七下。
$$
\begin{array}{c|cc}
  & A & Y\\\hline
 LY &3x^4+4x&4x^2\\
 L^2Y &1+6x^6&6x+3x^4\\
 L^3Y &2x^2+4x^5+x^8&6+x^3+x^6\\
 L^4Y &3x^4+4x&4x^2
\end{array}
$$
所以 $L^4Y=LY$。当 w 为非零非平方时，$w^4-w$ 非零，Y 的相应系数必须消失。由 (2) 得 (1) 第二行。这里比较的是局部整系数，未对有限长度做外推。

## 五　等号检验

取 $z=H^2$，有 $c(z)=5\lambda_2/24$。由 [Oberdieck–Shen–Yin 表 2](https://arxiv.org/pdf/1805.07001#page=13)：

* $t=2,\gamma=1$ 时，$\lambda_2=138240$，输出系数为 $28800$，三进赋值为二。
* $t=3,\gamma=2$ 时，$\lambda_2=945$，输出系数为 $1575/8$，七进赋值为一。

这两种极化均存在。例如第一种可取希尔伯特平方格中双曲平面上的 $e+2f$ 再沿保持它的周期一般移动，第二种来自三次四维体的直线簇。在这两种情形中，由命题 1.2 的实际曲线族解释，$H^2$ 的像来自拉格朗日曲面。第二种情形还能直接求出在全部整输入下的像，见[下一份](./37-cubic.md)。
