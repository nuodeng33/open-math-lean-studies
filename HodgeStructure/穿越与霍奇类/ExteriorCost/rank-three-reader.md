# 秩三双数上的非代数读数若存在，两条相邻箭头必须同时退化

**工作手证。** 沿[约化箭头泛秩一](./rank-one-reader.md)，设双数丛 $P$ 秩为三，$N$ 为一枚自同态。若 $[t]C_p(P,N)$ 超出复代数张成，则扣去一枚标量双数乘恒等后，有
$$
             \boxed{ \quad N^3=0,\qquad
                          \operatorname{rk}_{\rm gen} n=2.\quad }    \tag{1}
$$
其中 $n=N\bmod t$。在光滑射影双有理修改上，将泛旗 $\ker n\subset\ker n^2$ 延为子丛旗，依次记三份线丛为 $L_1,L_2,L_3$。则相邻两条箭头
$$
                       L_3\xrightarrow g L_2\xrightarrow f L_1
$$
的零除子必须相交。下文还在第 4 节给出更强的整除性必要条件。这一判别不要求变形保持任何旗。

## 1　先化成唯一的长三块

$N$ 在约化层有多个不同特征值时，可在全层分组分裂，每块秩至多二。逐块扣常数后应用[上页](./rank-one-reader.md)即得代数性。故可设 $N$ 的迹在双数环中为零，已扣去的标量双数只影响普通代数方向，$n$ 幂零。若 $n$ 泛秩不大于一，同样已证。余下 $n$ 在泛点是长三块。

沿图闭包的光滑解消选上面三份线丛，作光滑分裂，写
$$
 \bar\partial_P=\bar\partial_E+t\beta,\quad
 \bar\partial_E=\begin{pmatrix}
 \bar\partial_1&u&w\\0&\bar\partial_2&v\\0&0&\bar\partial_3
 \end{pmatrix},\qquad
 N=n+tT,\quad n=\begin{pmatrix}0&f&h\\0&0&g\\0&0&0\end{pmatrix}.
$$
$f,g$ 是非零全纯箭头，
$\bar\partial h=fv-ug$。$T_{31}$ 是全纯箭头，因为 $\bar\partial_E T=n\beta-\beta n$ 的最左下项。若它非零，$fgT_{31}$ 是非零常数，故 $f,g$ 处处同构。

若 $f,g$ 处处同构，可直接取回代数方向。令
$$
       \mathcal A=\mathbb C[t,x]/(t^2,\chi_N(x))
$$
其中 $\chi_N$ 为双数上的特征多项式，因修改底连通适当，其系数是标量双数。$P$ 经 $x=N$ 成为 $\mathcal A$ 上的线丛，因为每点模 $t$ 有循环向量，局部提起该向量后由 Nakayama 得一组基。沿底微分只对系数作用，普通插入迹因而是将这条线丛的普通陈特征乘 $x$，再取 $\mathcal A$ 到双数环的正则表示迹。线丛沿底的陈特征在 $\mathcal A$ 中为常值。确实扣掉约化线丛后，过渡取有限对数，首陈类来自底上的 $H^1(\mathcal O)\xrightarrow{d}H^1(\Omega^1)$，为零。故插入迹只沿普通代数方向。这也排除 $T_{31}\ne0$。

此后 $T_{31}=0$。置 $A=T_{21},B=T_{32},\eta=\beta_{31}$。有
$$
     \bar\partial A=g\eta,\qquad\bar\partial B=-\eta f,\qquad
                \bar\partial\eta=0,\qquad fA+gB=\lambda\in\mathbb C . \tag{2}
$$
若 $\lambda\ne0$，两零除子不相交。下面证明只要不相交即有代数性。

## 2　分开退化时可同时固定两份扩张

$f,g$ 无公共零点时，光滑改变旗的分裂即可令 $h=0$。具体用一枚上三角幺幂变换，其 $(1,2),(2,3)$ 项分别为 $x,y$，则 $h$ 改为 $h+fy-xg$。由无公共零点，此方程有全局光滑解。于是 $fv=ug$，可写成 $u=f\omega,v=g\omega$，$\omega$ 为普通光滑 $(0,1)$ 形式。由 $\bar\partial u=\bar\partial v=0$，得 $\bar\partial\omega=0$。再取 $x=fz,y=gz$ 可令 $\omega$ 加任一 $\bar\partial z$，且不改变 $h=0$。故可令 $\omega$ 谐和。此时仍有 (2)，相邻降位的 $A,B$ 在上述上三角换基中不变。写 $a=fA,\ b=gB$，则 $a+b=\lambda$。

## 3　两条交叉项抵消

取三条线丛各自的 Chern 联络直和，照[线丛积分公式](./split-lines.md)用 $F_i,\Gamma_{ij}$ 记曲率与幂和。沿底取谐和配对，$\alpha=\beta_{21},\ \gamma=\beta_{32}$。记 $T_i=T_{ii}$。对角方程给
$$
                 \bar\partial T_1=f\alpha-a\omega,\qquad
                -\bar\partial T_3=g\gamma-b\omega .                 \tag{3}
$$
展开 $p!$ 倍读数，除去 $\sum T_i F_i^p$，先在 $\partial$ 方向分部积分，余项是
$$
 -(\nabla f\wedge\alpha+\nabla A\wedge u)\Gamma_{12}
 -(\nabla g\wedge\gamma+\nabla B\wedge v)\Gamma_{23}
 -(\nabla f\wedge\nabla v\wedge\eta+\nabla g\wedge\nabla u\wedge\eta)
                         \sum_{i+j+k=p-2}F_1^i F_2^j F_3^k .        \tag{4}
$$
末和 $p=1$ 时记零。确实 $\operatorname{Tr}(T F^p)$ 只用两条相邻下位及对角。插入 $n$ 后使用 $[\nabla,\beta]$ 的项，可先按 $[\nabla,F]=0$ 将导数移到 $n$。$f$ 这一项沿反向只能直接用 $\alpha$，或取一份 $\nabla v$ 再接 $\eta$；$g$ 的一项同样只有两条路。因此得到 (4)。因 $\partial\omega=0$，$\nabla v=\nabla g\wedge\omega,\ \nabla u=\nabla f\wedge\omega$，两交叉项恰好抵消。

令 $L_f=\partial\log\|f\|^2$，$L_g$ 同理。由 (3)，
$$
  \nabla f\wedge\alpha+\nabla A\wedge u
              =L_f\wedge\bar\partial T_1+\partial a\wedge\omega ,
 \qquad
  \nabla g\wedge\gamma+\nabla B\wedge v
              =-L_g\wedge\bar\partial T_3+\partial b\wedge\omega .
$$
含 $\partial a,\partial b$ 的项在谐和配对下消失。其余按 Poincaré–Lelong 积分，平滑曲率剩余为
$$
           \sum T_i F_i^p-T_1(F_1^p-F_2^p)+T_3(F_2^p-F_3^p)
                              =(\operatorname{tr}T)F_2^p=0 .
$$
$f$ 每个不可约零分量上由 (3) 可知 $T_1$ 拉回解消后全纯，故常值；$g$ 上对 $T_3$ 同理。故剩余项分别是这些除子类乘 $\Gamma_{12},\Gamma_{23}$ 的常数加权和。可先作共同对数解消，所有留数都只用坐标 $d\log$。沿修改推回，所求代数性已得。

## 4　只有共同因子上的一份商值还可能留下来

若超出复代数张成，必有 $\lambda=0$。因已令 $\operatorname{tr}N=0$，特征多项式二阶系数为 $-t\lambda$，常数项为 $-tfgT_{31}$，全为零。Cayley–Hamilton 给 (1)。

在此情形局部取 $\eta=\bar\partial q$，$q$ 为光滑的 $L_3 L_1^{-1}$ 值函数。由 (2) 知
$$
          \tilde A=A-gq,\qquad \tilde B=B+fq
$$
全纯且 $f\tilde A+g\tilde B=0$。设 $D$ 为 $f,g$ 零除子的逐分量最小值。全纯局部环为唯一分解环，故 $\tilde A/g=-\tilde B/f$ 至多沿 $D$ 有极点。改变 $q$ 只增减一份全纯项，故两式给出同一份
$$
            \mathfrak h\in H^0\!\left(X',
              L_3L_1^{-1}(D)/ L_3L_1^{-1}\right)
$$
（$X'$ 为当前修改）。因为 $T_{31}=0$，上三角换基不改 $A,B$ 的相应商值。改变双数分裂只改动 $\tilde A/g$ 一份无极点项。

若 $\mathfrak h=0$，则 $H=A/g=-B/f$ 延成全局光滑箭头，且 $\bar\partial H=\eta$。以底层单一 $(3,1)$ 分量 $-H$ 作为双数换框的一阶项，可同时将 $A,B,\eta$ 化为零。这时 $\beta_{21},\beta_{32}$ 均闭，$T$ 上三角。尽管 $h$ 可能非零，插入迹内所有需要它的项均需 $\beta_{31}$，因此全消失。$f,g$ 各自只接反向一枚相邻形式。按[线丛积分公式](./split-lines.md)直接推得代数性。

所以若有非代数读数，必有 $D\ne0$ 且 $\mathfrak h\ne0$。特别仅在余维二相交的两份相邻退化还不够。此页未证明这个共同除子上的商值一定消失。
