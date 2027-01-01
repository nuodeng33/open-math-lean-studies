# 361　三枚相等分数和另一组三枚分数之间的二次变换。第一侧的三次曲线

沿 [347](./347-all-root-models.zh.md)，现在取 $s=3$。该文与 [343](./343-cyclic-periods.zh.md) 的全非零字符计算原样成立。边界仍只有环面及穿孔直线，补集欧拉数为三，顶式及三个局部指标表不变；后续使用 $s\ge4$ 的图芽判定则要另做。

给 $0<a=k/b<1$，$k,b$ 正整数。准备在两份光滑射影曲面之间实现
$$
       (a,a,a)\text{ 在 }y\qquad\longleftrightarrow\qquad
       (a/2,(1+a)/2,1-a)\text{ 在 }x=-\frac{4y}{(1-y)^2}.           \tag{1}
$$
避开 $y=0,1,-1$。下面不从超几何函数的二次变换推出一份代数对应，而直接在两个椭圆曲线族上构造。只需开部上的有限有理对应，最后取图闭包和特征投影。

## 一　首侧按三因子之积作铅笔

在 $u_1u_2u_3=y$ 上置
$$
        \tau=(1-u_1)(1-u_2)(1-u_3)=(1-y)t,\qquad R^b=t.
$$
$R$ 可由三枚 $z_i$ 的积除以常数根取得。顶式忽略只依赖参数的非零常数，为
$$
                         R^{-k}\,d\log u_1\wedge d\log u_2.          \tag{2}
$$

取 $\delta^3=y$，置 $u_1=\delta p/q,\ u_2=\delta q/r,\ u_3=\delta r/p$。$[p:q:r]$ 在开部由三枚 $u_i$ 唯一恢复，曲线为
$$
             (q-\delta p)(r-\delta q)(p-\delta r)-\tau pqr=0.
$$
取三次本原根 $\zeta$，按 $p=P+Q+S,\ q=P+\zeta Q+\zeta^2S,\ r=P+\zeta^2Q+\zeta S$ 作线性变换。记
$$
 \begin{split}
 A&=(1-\delta)^3-\tau,\quad B=(1-\zeta^2\delta)^3-\tau,\quad
 C=(1-\zeta\delta)^3-\tau,\\
 d&=1-y-\tau,\qquad ABC=d^3-27y\tau.
 \end{split}
$$
方程成为 $AP^3+BQ^3+CS^3-3dPQS=0$。最后一式可由
$\prod_{i=0}^2(d-3\zeta^i\delta+3\zeta^{2i}\delta^2)$ 直接展开。按 $t$ 开三枚三次根，并在一份有限主导覆盖上作
$$
    P'=A^{1/3}P,\quad Q'=B^{1/3}Q,\quad S'=C^{1/3}S,\quad
    h=A^{1/3}B^{1/3}C^{1/3},\quad K=d/h.
$$
这三次曲线是 Hesse 形 $P'^3+Q'^3+S'^3-3K P'Q'S'=0$，一般 $t$ 光滑。

## 二　到同一张 Weierstrass 曲线

令 $F=P'+Q'+KS'$，置
$$
          \xi=S'/(hF),\qquad Z=\sqrt{-3}(P'-Q')/F .
$$
直接展开，Hesse 方程乘四成为
$$
           3(P'-Q')^2F+F(F-3KS')^2+4(1-K^3)S'^3=0.
$$
故双有理地得到
$$
                  E_t:\quad Z^2=(1-3d\xi)^2-108y\tau\,\xi^3.       \tag{3}
$$

需要注意 $h$ 不是沿 $t$ 的常数。下面核对 (2) 中它恰好消去。在固定 $y$ 的曲面上，$d\log u_1\wedge d\log u_2$ 是 $r=1$ 上 $dp\wedge dq/(pq)$。将它按参数 $d\tau$ 取相对形式，得到原三次式的平面留数，差一个固定号。因为原三次方程对 $\tau$ 的导数为 $-pqr$。作 Fourier 变换只给固定非零常数，按三次根缩放再乘 $1/h$。这里用射影留数分子 $\iota_{\rm Euler}(dp\wedge dq\wedge dr)$ 线性换元乘行列式。

再用 $(F,\xi F,ZF)$ 作齐次坐标，反向恢复 $(P',Q',S')$ 的行列式为常数乘 $h$。确实 $S'=h\xi F$，$P'+Q'=F-d\xi F$，$P'-Q'=ZF/\sqrt{-3}$。三次方程在 $F=1$ 中是 (3) 乘固定常数。故留数变成常数乘 $d\xi/Z$，总共不留 $h$。相对于 $t$ 改坐标产生的其它微分在外乘 $dt$ 后全为零。

**结果。** 两份开曲面在 $R^b=t$ 上经有限换底有实际对应，(2) 与
$$
                        R^{-k}dt\wedge d\xi/Z                       \tag{4}
$$
的拉回相差非零常数，只许依赖 $y$ 和选定的常数根。即使所用三次根使换底有多个分量，任取一个支配分量即可。
