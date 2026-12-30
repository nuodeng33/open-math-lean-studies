# 用一个有重数的点实现整个延拓方程

续[第 181 份](./181-matrix.md)。给定任意 d 次齐次式 $Q(u,v)$，假设至少有两个不同的一次因子。以下构造一个真实稳定秩二丛，使正线的完整形式延拓方程正好为 Q，代价等于 $\ell(Q)-1$。

## 一　与 Q 对偶的有限代数

在仿射平面 $z=1$，设
$$
    R=\mathbb C[x,y],\quad
    \lambda(g)=(g(\partial_u,\partial_v)Q)(0,0),\quad
    I=\{g\mid \lambda(gh)=0\ \forall h\in R\},\quad
    A=R/I.
$$
x，y 表示仿射坐标。代数 A 分次，只支撑在原点，次数大于 d 的部分为零。配对 $(g,h)\mapsto\lambda(gh)$ 在 A 上完全非退化。只允许次数和为 d 的项配对，i 次与 $d-i$ 次之间的秩正好是 $r_i(Q)$。故
$$
       \dim A=\ell(Q),\quad
       A_0=\mathbb C,\quad \dim A_d=1.
$$

A 的底层理想 $\operatorname{Ann}_A(x,y)$ 恰为 $A_d$，因为任一更低次数的非零齐次元素可用正次数元素配到非零。I 没有一次项，否则 Q 沿某个非零方向的导数恒为零，只能是一个一次式的幂。

I 由两个齐次多项式 $a,b$ 生成。具体地，对 A 作 x、y 的两元 Koszul 复形，零阶与二阶同调各一维，故一阶同调二维。这一阶同调就是
$\operatorname{Tor}_1^R(A,\mathbb C)=I/(x,y)I$。分次 Nakayama 给出断言。a、b 无共同因子，次数分别记为 s 和 t，$2\le s\le t$。它们在 Y 中也只交在 $[1:0:0]$，给出零维完全交 Z，没有无穷远分量。Koszul 消解得
$$
         \sum_i\dim A_i\,q^i=(1+\cdots+q^{s-1})(1+\cdots+q^{t-1}),
          \qquad s+t=d+2,\qquad st=\ell(Q).
$$

## 二　一个没有基点的三元组

直接定义 E，
$$
   0\longrightarrow \mathcal O(1-s-t)
     \xrightarrow{(z^{s+t-2},-b,a)}
       \mathcal O(-1)\oplus\mathcal O(1-s)\oplus\mathcal O(1-t)
     \longrightarrow E\longrightarrow0 .                         \tag{1}
$$
三元组没有共同零点，所以 E 是秩二向量丛。由 Koszul 消解得
$$
      0\longrightarrow\mathcal O(-1)
       \longrightarrow E\longrightarrow I_Z(1)\longrightarrow0 .
$$
因此 $\det E=1$，$c_2(E)=st-1$。由 (1) 及 $s,t\ge2$ 得 $H^0(E)=0$。任一非负次数秩一子层会在取双对偶后给出 E 的非零截面，故 E 稳定。沿 $z=0$，(1) 第一分量恒零，因此中央正是指定的分解。

## 三　完整延拓方程

把 (1) 分别扭 $-1,-2$，取上同调再用 Serre 对偶。记 $S=\mathbb C[z,x,y]$。得到
$$
 \begin{aligned}
        H^1(E(-1))^\vee&=(S/(a,b))_{d-1}=A_{\le d-1},\\
        H^1(E(-2))^\vee&=(S/(z^d,a,b))_d=A/\mathbb C .
 \end{aligned}
$$
右侧等号均用 $z=1$。直线方程给出的对偶映射正是
$$
          A_{\le d-1}\xrightarrow{\ \times(1+ux+vy)\ }A/\mathbb C .
$$
取对偶不会改变行列式的主理想。因 $1+ux+vy$ 在 A 上总可逆，把目标商掉的直线逆移到源端，行列式理想即由
$$
        \lambda\big((1+ux+vy)^{-1}\big)
                 =(-1)^d d!\,Q(u,v)
$$
生成。具体地，在源的基后补一列目标中常数 1 的原像，就得到 A 上的方阵。沿这最后一列展开只读 $A_d$ 上的分量，补列前后相差的因子只是一个单位。这个推导在整个参数仿射平面上有效，任意非约化基变换也保留等式。

由第 181 份第一节所证，中央仅有一维核，故行列式的理想就是完整延拓方程的理想。特别是 Q 有几个因子、有多少重数，都对应于同一份实际稳定丛的一条正线。这同时给出第 180 份 (1)、(2) 的上界。
