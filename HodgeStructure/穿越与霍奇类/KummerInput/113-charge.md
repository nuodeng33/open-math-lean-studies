# 把十四个仍有误差的方向一起计费

这是 [111](./111-matrix.md) 的推论。一旦十九负轴都给正读数，不是每个输入都自动通过新的必要检验。记 $F$、$U_8,V,m,W,\tau$ 如该稿，假定输入在完整标架上给出精确对角混合映射
$$
             T(\xi_i)=-mr_i P_i,\qquad
     r_i=1\quad(\xi_i\in U_8),\qquad 0<r_i\le1\quad(\xi_i\in V).
$$
记 $d=\dim V=14$，$S=\sum_{i\in V}r_i$。以下 $i\in V$ 指对应单位基在 V。令 $E=-w_0=-\langle W,P_0^2\rangle/N$。设 $\tau>0,E>0$。若 $F$ 没有严格提高总迹的同中心稳定实现，则
$$
  \boxed{\quad
     \frac{m^2}{\tau E}
        \le\frac{16(d-1)S}{\displaystyle\sum_{j\in V}J_j^2/r_j}
        \le\frac{16(d-1)(S/d)^2}
                   {(8+(d-2)(S/d)^2)^2},\qquad
  J_j=8+\sum_{i\in V}r_i^2-2r_j^2 .
      \quad}                                                         \tag{1}
$$
若 $\tau=0$ 或 $E=0$，矩阵必要条件在 $m>0$ 时本身已失效。将 $\rho=S/d$ 写成补空间平均值，式右端就是
$$
                   \frac{208\rho^2}{(8+12\rho^2)^2}.
$$
因此对给定正的无量纲比值 $m^2/(\tau E)$，过小的平均值必可继续改进。所有估计都可由二陈计算，不读取更高次。此处尚未断言 [108](./108-rank-two.md) 的具体深层输入会违反 (1)。

## 一　纯环面费用

对每个负单位 $P_i$ 都有
$$
                         w_i\ge -E .
$$
取射影超全纯联络，在环面切向把去迹曲率写成若干个实二式 $\omega$ 乘酉李代数正交标架。按 Chern–Weil 公式，$W$ 在和常系数四式配对时是 $\omega^2$ 的正权积分。确实反 Hermite 矩阵上的负迹型正定，$\operatorname{ch}_2$ 的负号恰抵消。每个 $\omega$ 与正三面交换且本原。反对称正交算子 P 满足
$$
     \langle \omega^2,P^2\rangle
       =2\langle\omega,P\rangle^2
                          -\operatorname{tr}(\omega P\omega P)
       \ge -2\|\omega\|^2 .
$$
等式由 [109](./109-occupied.md) 的一次收缩给出，不等式由 Frobenius 内积的 Cauchy 不等式。右端恰是 $P=P_0$ 时的值，因为 $\omega$ 与 $P_0$ 交换且正交。积分后即得，且 $E\ge0$。

原来五个负轴及正三轴形成同步活动面，故对每个旧负向 $w_i=E$。可令 $(P_0,P_i)$ 同步作双曲转动，四式 $W$ 不变。具体取一次的自伴生成元 $R=-P_i P_0$，其指数在外二次上将 $P_0$ 送至 $cP_0+sP_i$，$c^2-s^2=1$。在欧氏内积中把该作用移到四式一侧，因原一次作用自伴，W 不变。故
$$
 \langle W,(cP_0+sP_i)^2\rangle=\langle W,P_0^2\rangle .
$$
把 s 换号相加，得到所要的等式。

## 二　对角代价同时求和

由 [111 式 (2)](./111-matrix.md) 在 $D=P_j$、$u$ 沿同一轴的二维限制取行列式，得到
$$
        m^2 J_j^2\le 8\tau r_j(-A_j).
$$
其中 $A_j$ 在 [109](./109-occupied.md) 定义。上节已得原五向与正向的贡献在各 $A_j$ 中相消。故
$$
       -A_j=\sum_{i\in V} r_i(E-w_i)+2r_j w_j .
$$
对 $j\in V$ 求和时出现
$$
        \sum_{j\in V}(-A_j)
               =d E S-(d-2)\sum_{j\in V}r_j w_j
               \le 2(d-1) E S .
$$
这也说明不必对每个 $w_j$ 另找统一上界，利用同一份纯表即可。立得 (1) 第一项。最后用
$$
       S\sum_{j\in V}J_j^2/r_j\ge(\sum_{j\in V}J_j)^2,\qquad
       \sum_{j\in V}J_j=8d+(d-2)\sum_{j\in V}r_j^2
               \ge8d+(d-2)S^2/d .
$$
证毕。

## 三　全部取满时的核对

若 $F$ 本身的整表已经在全部二十二方向同步，且 $r_i=1$，则上节第一步可用 $w_i=E$ 于全部十九负向，从而 $-A_j=2E$，$J_j=20$。若不存在更高总迹，必要条件加强为
$$
                         25m^2\le \tau E .
$$
不能把这一条满额条件直接用于只同步八向的输入。也不能只据 (1) 对单个输入的检验就声称整个全称问题成立。
