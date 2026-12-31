# 高次截面的有理周期逼近 III　只用普通极端性就能规定全部系数区间

保持 I 的 $v\times w$ Betti 矩阵 $F$，$w=r+1$，最大范数。以下结论适用于任意一份通常意义下非 VWA 的固定矩阵，即对每个 $\epsilon>0$ 有
$$
        \|Fq-p\|_\infty\ \ge\ c_\epsilon\|q\|_\infty^{-w/v-\epsilon}
             \qquad(0\ne q\in\mathbb Z^w,\ p\in\mathbb Z^v).
                                                               \tag{1}
$$
强乘法结论仍用于 I 中**每一份**近最优解都同时饱和各个坐标。本页只问能否找到指定区间中的解。此时可完全省去乘法极端性。

## 一　任意平移方盒内的精确计数

令 $T\ge2$，$0<\rho\le1/2$。取任意实 $\xi\in\mathbb R^w,\theta\in\mathbb R^v$，记
$$
 N(T,\rho;\xi,\theta)=
 \#\{(q,p)\in\mathbb Z^w\times\mathbb Z^v:
          \|q-\xi\|_\infty\le T,\ \|Fq-p-\theta\|_\infty\le\rho\}.
$$
则所有中心同时满足
$$
 \begin{aligned}
    N(T,\rho;\xi,\theta)&\le T^{o(1)}\max(1,T^w\rho^v),\\
    N(T,\rho;\xi,\theta)&=(1+o(1))(2T)^w(2\rho)^v
          \quad\text{若 }T^w\rho^v\ge T^\delta,\quad\delta>0\text{ 固定}.
 \end{aligned}                                                     \tag{2}
$$
也允许把各边乘以预先指定的正常数，主项改为相应体积。闭盒端点按上式直接计数，不需泛位移。

为证此，置 $d=w+v$，$R=(T^w\rho^v)^{1/d}$，$Q=T/R=(T/\rho)^{v/d}$。行列式绝对值为一的格
$$
       \Lambda_Q=\{(Q^{-1}q,Q^{w/v}(Fq-p)):q\in\mathbb Z^w,p\in\mathbb Z^v\}
$$
将问题化为半边长皆为 $R$ 的平移盒格点计数。该格的最短非零向量长度至少 $Q^{-o(1)}$。事实上小于一的向量必有 $0<\|q\|_\infty\le Q$，由 (1) 其第二块长度至少为 $c_\epsilon Q^{-\epsilon}$。由 [Minkowski 第二定理](https://pub.math.leidenuniv.nl/~evertsejh/Minkowski.pdf#page=8)，末个逐次极小值至多 $Q^{o(1)}$，故有 $d$ 枚独立向量皆不长于此界。它们生成的子格已有 $O_d(Q^{o(1)})$ 的覆盖半径，原格也有。因此可用欧氏 Voronoi 基本域将平移盒的格点数夹在各边缩短及加长 $Q^{o(1)}$ 量之后的体积之间。

若 $\rho\ge T^{-w/v}$，则 $Q\le T$，上述比较给 (2)。若 $\rho<T^{-w/v}$，先将 $\rho$ 增大到 $T^{-w/v}$ 再用上界。这一点避免在半径超多项式小时误将 $Q^{o(1)}$ 当作 $T^{o(1)}$。

## 二　指定分母和符号，无须寻找最好的输入方向

给定任何具有非空内部的固定有界盒 $I\subset\mathbb R^w$，其第一坐标范围包含在 $[c,1]$ 中，$c>0$。取任意 $T$ 及任意目标 $\theta$。由 (2) 可在 $TI$ 内找到 $q=(m,q_1,\ldots,q_r)$ 满足
$$
                   \operatorname{dist}(Fq-\theta,0)
                                     \le T^{-w/v+o(1)} .
$$
对任意固定的 $\eta>0$ 取 $\rho=T^{-w/v+\eta}$，主项趋于无穷即可。上界对全部目标同时成立，允许目标依赖 $T$。特别 $m$ 可规定在 $[0.9T,T]$，每个其它系数也可指定正负号及相互独立的固定比例区间。结合 (1)，零目标的归一化最小误差仍严格为 $T^{-1-w/v+o(1)}$。非零目标没有逐个目标的同样下界，因为它本身可能是某个预算正好能取到的点。

任何固定模数的同余条件也可加入。取 $q=q_0+Dq'$，$D$ 为正整数。矩阵 $D F$ 仍满足 (1)，将 $q_0$ 的贡献并入目标，用相应常数比例盒即可。故可以只用一份事先选定的整格陪集。对原簇周期读数，只需清掉代表的挠分量，不需要调整变分。

## 三　全部候选的覆盖数与逐点自由

对任意 $1\le K\le c_0T^w$，$c_0$ 固定充分小。先选一份 $K$ 行以内的有序输入表 $\mathcal L$，每行 $q=(m,q_1,\ldots,q_r)$ 需满足 $1\le m\le T$，$|q_i|\le T$。要求观察目标 $\theta$ 后只从该表中取一行。最小的最坏归一化误差满足
$$
 \frac{1}{2TK^{1/v}}
   \ \le\ \inf_{\mathcal L}\sup_{\theta\in\mathbb R^v/\mathbb Z^v}
         \min_{q\in\mathcal L}\frac{\operatorname{dist}(Fq-\theta,0)}m
   \ \le\ \frac{K^{-1/v+o(1)}}{T}.
$$
上界中的 $o(1)$ 按 $K\to\infty$ 取，有限 $K$ 时只需常数上界。下界是 $K$ 个最大范数球的总体积至少为一。上界取 $L=\lfloor K^{1/w}\rfloor$，将 $[0,L)^w$ 的全部整数点平移到第一坐标至少 $T/2$ 的位置。该表甚至可在观察 $F$ 前预定。由 (2) 对全部目标应用半边长与 $L$ 同阶的方盒上界。若表必须恰有 $K$ 行，任意补足不增加代价。

若允许在看到 $F$ 后、看到目标前选表，$K=l^v$ 为完全幂且 $K\le T^{w-\delta}$，则还可把上界常数做到 $1/2+o(1)$。取靠近 $m=T$ 的一份边长 $T^{1-\delta/(2w)}$ 的整数盒，对边长为 $1/l$ 的标准环面网格每个中心各选一行。由 (2) 其误差一致为 $o(1/l)$，各分母均为 $(1+o(1))T$。所以此情形连首项常数也与体积下界相同。

上述覆盖对所有环面目标取最坏值。原问题的目标为零，此处的体积下界不可直接当作零目标上的下界。下一页计算预先选表后，在单独零目标上几乎处处出现的实际代价。
