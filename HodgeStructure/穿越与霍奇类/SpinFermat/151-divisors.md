# 151　平方二 Fermat 双平面的十九条有理本原轴

取
$$
       S:\quad w^2=x^6+y^6+z^6\quad
                   \subset\mathbb P(1,1,1,3),\qquad
       h=c_1(\mathcal O_S(1)).
$$
分支曲线光滑，故 S 是平方二极化 K3，参见[双平面计算](../SpinCycle/144-double-plane.md)。下面明确给出十九枚彼此独立的本原除子类。只需用平面线、二次曲线和整数交阵。

记 $x_0=x,x_1=y,x_2=z$，下标模三。取 $\xi=\exp(\pi i/6)$，令
$$
         \lambda_k=\xi^{2k+1},\qquad
         a_r=2^{-1/3}\xi^{2r},\qquad \epsilon_r=(-1)^r
               \quad(0\le k,r\le5).
$$
于是 $\lambda_k^6=-1,\ a_r^3=\epsilon_r/2$。定义曲线

$$
\begin{array}{ll}
 T_{j,k}:& x_{j+1}=\lambda_k x_{j+2},\quad w=x_j^3,\\
 Q_{j,r}:& x_{j+1}x_{j+2}=a_r x_j^2,\quad
                w=x_{j+1}^3+\epsilon_r x_{j+2}^3 .
\end{array}
$$
第二行满足原式，因为交叉项 $2\epsilon_r(x_{j+1}x_{j+2})^3=x_j^6$。两种曲线都同构于相应平面曲线，故都是光滑有理曲线、自交为 $-2$。与 h 的交数分别为一、二。取对应的本原整类
$$
                       D_{j,k}=2T_{j,k}-h,\qquad
                       B_{j,r}=Q_{j,r}-h.
$$

## 一　交数

以下各个相异平面曲线的交点都不在分支曲线上，故同一张覆盖上按平面重数计，不同张则不相交。公式同时说明这一点。

* 两条不同的 T，若 j 相同，则在一个坐标点的同一张上横交一次。若 j 不同，循环排列后令两条线为 $y=\lambda_k z,\ z=\lambda_l x$。唯一交点各坐标非零，在同一张上恰当 $(\lambda_k\lambda_l)^3=1$，即 $k+l$ 奇。
* 任意 T 与任意 Q 恰交一次。可设 T 为 $y=\lambda_k z$。对 $Q_{0,r}$，令 $z=1$，则 $x^2=\lambda_k/a_r$ 给两个相反解，只有一份的 $x^3$ 与指定 w 相等。对 $Q_{1,r}$，一处是 $[1:0:0]$，同张恰当 $\epsilon_r=1$。另一处取 $z=1,\ x=a_r\lambda_k^2$，此时 $x^3=-\epsilon_r/2$，而 Q 上 $w=1/2$，同张恰当 $\epsilon_r=-1$。对 $Q_{2,r}$，坐标点 $[1:0:0]$ 总同张，另一处 $z=1,\ x=a_r/\lambda_k$，因 $\epsilon_r y^3\ne0$ 不同张。
* j 相同但 r 不同的两条 Q，设 j 为零。交点 $[0:1:0]$ 与 $[0:0:1]$ 的平面重数都为二。前者总同张，后者恰在两枚 $\epsilon$ 相同时同张。故交数为 $2+2[\epsilon_r=\epsilon_s]$。
* j 不同时循环排列成 $Q_{0,r},Q_{1,s}$，记 $\epsilon=\epsilon_r,\ \delta=\epsilon_s$。共四个不同的平面交点。$[0:0:1]$ 同张恰当 $\epsilon=1$。另三处取 $x=1,\ y^3=u=a_r/a_s,\ z^3=\delta u^2/2$。因 $|u|=1$，两份 w 都不为零。同张条件
$$
                 2u+\delta(\epsilon-1)u^2-2\delta=0 .
$$
当 $\epsilon=1$ 时等价于 $u=\delta$，即 $r\equiv s\bmod 3$。当 $\epsilon=-1$ 时用 $u^3=-\delta$ 及
$u^3+\delta=(u+\delta)(u^2-\delta u+1)$，条件变为 $u\ne-\delta$，即 $r\not\equiv s\bmod 3$。因此交数为
$$
        [\epsilon=1]+3\big[\, (r\equiv s\bmod 3)
                                          \ \Longleftrightarrow\ (\epsilon=1)\,\big] .
$$

## 二　取十九枚

本原表中的三种交数为 $4(T\cdot T')-2,\ 0,\ Q\cdot Q'-2$。按下列顺序取十九枚。

| 类型 | 第一下标 j | 第二下标 |
|---|---|---|
| D | 0 | 0,1,2,3,4 |
| D | 1,2 | 每行 0,1,2,3 |
| B | 0 | 0,1,2,3 |
| B | 1 | 0,1 |

交阵行列式为 $-2^{29}3^{11}=-95105071448064$。整数消元见[fermat.py](./fermat.py)。故这些类独立。加 h 后已满 $h^{1,1}=20$。以下按表中顺序记为 $d_1,\ldots,d_{19}$，对应线丛记作 $L_1,\ldots,L_{19}$。
