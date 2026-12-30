# 曲面核能在两行之间保留多少强度

曲面核把点行送进混合行时，两行合计保留多少强度？以下给出一个精确的平方余项。[118](./118-schur.md) 对任意 Schur 函子核验证其关键不等式。

## 一　归一记号

沿一个二阶等距标记 $\psi$ 对齐两个 K3 曲面，记点类 $p_x,p_y$。曲面核的去中心每秩陈表为
$$
       1-c_X p_x-c_Y p_y-\kappa\Gamma_\psi+b p_xp_y .
$$
置 $A=c_X-1,\ B=c_Y-1,\ E=b-c_Xc_Y,\ \kappa\ne0$。若再张一份只来自输入曲面的因子，点费用为 $a$，则 A 增加 a，B、$\kappa$、E 不变。

输入普通丛按 X 上的零、二、四次的每秩去中心表为 $(W,M,-\tau W+P)$，尚未乘曲面的 Todd 平方根。按环面次数有 $W_0=1,W_2=0,P_0=0$。记 $w=\tau-1$，剩余中心 $\lambda$ 垂直 M 的整个曲面支撑，$\nu=-\lambda^2/2>0$。假定沿 X 的积分在一次有正秩。以下只从这些数据计算，不断言任一核有此性质。

令 $s=w+\nu+A$。乘 $e^\lambda(1+2p_x)$，沿 X 积分并带一次移位负号，尚未除输出秩及重新居中时有
$$
        N=sW-P,\quad R=\kappa(M+\lambda W),\quad
        L=-c_Y N-EW .
$$
实际正秩给 $s>0$。扣掉新曲面中心 $\kappa\lambda/s$、环面中心 $-P_2/s$ 后，记 $f=\exp(P_2/s)$。得到
$$
 \begin{aligned}
  W'&=f(W-P/s),\qquad M'=f(\kappa M/s+\kappa\lambda P/s^2),\\
  u'&=\tau'-1=B+E/s-\kappa^2\nu/s^2,\qquad
  P'= fP\,(2\kappa^2\nu-E s)/s^3 .
 \end{aligned}
$$
旧列共同乘 $\kappa/s$，在方向 $\lambda/\sqrt\nu$ 上新增一枚混合二式。在选定的目标二式上，若原来 $P_2$ 的系数为 d，旧列的正倍率为 m，新增混合系数和残余点系数按该旧列重新归一，并将后者再除 $\sqrt{u'}$，其平方分别是
$$
       r^2=\frac{4\nu d^2}{s^2 m^2},\qquad
       z^2=\frac{(2\kappa^2\nu-Es)^2 d^2}
                       {\kappa^2 s^4 m^2 u'} .
$$
第二式要求 $u'>0$。

## 二　把两个平方相加

设 $B>0$，令 $x=E/(2\kappa\sqrt B),\ l=\kappa/(2\sqrt B)$。相加时中间两项抵消，
$$
  r^2+z^2=\frac{d^2}{m^2}\,
      \frac{4B\nu+E^2/\kappa^2}{B s^2+E s-\kappa^2\nu}.
$$
倒过来写有效分母，完成平方得到
$$
\boxed{\begin{aligned}
  \frac{B s^2+E s-\kappa^2\nu}{4B\nu+E^2/\kappa^2}
    &=\frac{(s+2lx)^2}{4(\nu+x^2)}-l^2\\
    &=w+\left(A-\frac{(E-\kappa^2)^2}{4\kappa^2 B}\right)
       +\frac{(w+A-\nu+2lx-2x^2)^2}{4(\nu+x^2)} .
\end{aligned}}                                                      \tag{1}
$$
于是只要
$$
              |E-\kappa^2|\le2|\kappa|\sqrt{AB},                   \tag{2}
$$
且 $w>0$，就有 $r^2+z^2\le d^2/(m^2 w)$。当 $d\ne0$，同时无损需要 (2) 取等及末项为零。若 $B=0,E=\kappa^2,A\ge0$，直接用上方相加公式得到分母 $w+A$。特别地，原始等价核 $A=B=0$ 时完全保持该和。

若在已占的这条线上再作标准等价核变换，令剩余长度为 $L$。按 [02](./02-transform.md)，投影按符号定向后可变为
$$
               \frac{u'-L^2}{u'+L^2}r+
                          \frac{2L\sqrt{u'}}{u'+L^2}z .
$$
允许任意有符号实 L 时，其最佳绝对值是 $\sqrt{r^2+z^2}$。能否选到对应整线或实现所需的中次集中，是另外的几何问题。

## 三　有额外一份秩二切片的对称幂

以秩二反射核的第 n 对称幂为主体，另保留原秩二核在一枚辅助参数点的限制。写 $c=n(n+2)/3,\ g=(5c-4)/2$。由对称幂的二次、四次权矩或 [118](./118-schur.md)，有
$$
      A=c,\qquad B=c-1,\qquad \kappa=c/2,\qquad E=\kappa g.
$$
于是 (1) 右侧变成
$$
      w+1+\frac{(c-1)(w-\nu-3c/2+2)^2}{4\nu(c-1)+g^2}.            \tag{3}
$$
额外切片只加一个单位的基准费用。在连续参数上取 $w=\nu+3c/2-2$ 就能让余项归零。即使在这个位置，两个读数也可能仍是同一条方向。实际 $M'$ 的新增行和 $P'$ 都是 $fP$ 的标量倍，故只对同一份物体继续作线性环面变换，不会将二者变成独立输入。
