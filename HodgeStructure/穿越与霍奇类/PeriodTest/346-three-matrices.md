# 346　三次矩阵的系数可以直接配出，只剩两个标量等式

采用 [345](./345-binary-pencil.md) 中六枚单列，四十二对同步的记号。以下全在 331 的原半局部环计算，不先开根。给每个同步对 $j$ 记 $B_j$ 为该对两项 $A_i$ 的和。取
$$
       x,y,z\in I_Z,\qquad \lambda,p\ \text{为单位}.
$$
取一份**精确**定义的三次项
$$
   u=\frac{z x y}{p},\quad D=z+u,\quad
   L=z+(\lambda-1)x+(\lambda^{-1}-1)y,\quad b=p-DL .
$$
于是 $b$ 是单位。设有如下两个等式，其中 $h_j\in I_Z$，$s$ 为原环单位：
$$
(A_1+\lambda A_4)x+(A_3+\lambda^{-1}A_6)y
       -(A_1+A_3+A_5)z+(A_2-A_5)u+\sum_j B_j h_j=0,                 \tag{1}
$$

$$
\Phi=s^2\,\frac p b.                                             \tag{2}
$$

**结论。** 这给出三次实际平展参数盖的施工。可使带号次数为一，因而 330 的未归一带号交数绝对值为 $2^{89}\,90!$。

## 一　三张一次矩阵

给六枚单列的 $d_i$ 依次取
$$
                         x-z,\quad u,\quad y-z,\quad
                      \lambda x,\quad -D,\quad \lambda^{-1} y ,
$$
同步的每对取 $h_j$。于是 (1) 就是 345 的一次关系。置
$$
 M(t)=s
 \begin{pmatrix}t+d_1&1\\0&t+d_2\end{pmatrix}
 \begin{pmatrix}t+d_3&0\\ b&t+d_4\end{pmatrix}
 \begin{pmatrix}t+d_5&1\\0&t+d_6\end{pmatrix}
 \begin{pmatrix}1&L/b\\D&-1\end{pmatrix}.
$$
末项行列式是 $-1-DL/b=-p/b$，故行列式已经正确。再查迹为零。令 $g=L/b$。前三项相乘后，取迹所需的组合给
$$
\begin{aligned}
 s^{-1}\operatorname{tr}M(t)
  ={}&(t+x-z)(t+y-z)t-(t-z)(t+\lambda x)(t+\lambda^{-1}y)\\
    &+b\big(-u+g(t+u)(t-D)\big).
\end{aligned}
$$
三次、二次、一次系数分别为
$$
             1-1,\qquad -L+bg,\qquad zL-zbg ,
$$
常数项为 $zxy-bu-bg\,uD=zxy-pu$，全为零。于是 345 中的多项式恒等式已由这份构造给出，无须再取特征值核查。

## 二　为什么带号次数正好为一

在 $Z$ 上，$s^2=1$。除去 $s$，上述矩阵限制为
$$
           \begin{pmatrix}
               t^3+pt& -2t^2-p\\
               pt^2& -t^3-pt
           \end{pmatrix}.
$$
特别 $t=0$ 时仍非零。对这份去掉 $s$ 的矩阵，两张特征线为
$$
                  [2t^2+p:pt],\qquad [1:t] .
$$
它们分别对应 $+t^3,-t^3$，次数为二、一，因 $p$ 是单位，没有公共零点。故 345 有两枚正号及一枚负号，或同时反号。沿不可约 $Z$ 固定 $s$ 的号，取到正一的带号次数。

## 三　第一式可以整体满足

例如，令 $\mu,R$ 是另外两枚单位，置
$$
  a=A_1+\lambda A_4+\mu A_3+\mu\lambda^{-1}A_6,\qquad
           w=A_1+A_3+A_5,\qquad h=A_2-A_5 .
$$
取
$$
     z=a,\qquad x=w(1-hw R),\qquad y=\mu x,\qquad
          p=\frac{\mu(1-hwR)^2}{R},\qquad h_j=0 .
$$
则 $u=a w^2R$，(1) 变成 $ax-wa+h a w^2 R=0$。于是若
$$
        \Phi^{-1}\sim
        1-\frac{R(1+w^2R)}{\mu(1-hwR)^2}\,
             a\big[a+(\lambda-1)(1-\mu/\lambda)w(1-hwR)\big]           \tag{3}
$$
就可直接使用。这里 $\sim$ 表示相差实际单位的平方。下页把 (3) 用在一个全标号检验上。没有预设 331 的几何输入已经满足它。
