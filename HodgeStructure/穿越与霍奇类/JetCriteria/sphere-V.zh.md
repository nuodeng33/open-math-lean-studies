# 球面上的霍奇类（五）允许类的一致逼近，以及精确的单位误差

**工作手证，待复核。** 保持 [IV](./sphere-IV.zh.md) 的 $A,Q,\mathcal C,K,j,\zeta$。用线性坐标
$$
       z=(a+b,\sqrt{-1}(a-b))\in\mathbb C^{N+2},
       \qquad z\cdot z=4\sum_{i=0}^p a_i b_i.
$$
点积是复双线性型。将 $z=x+\sqrt{-1}y$ 看成两列实矩阵 $(x,y)$，度量取该矩阵从 $\mathbb R^2$ 到 $\mathbb R^{N+2}$ 的算子范数。故 $\mathcal C^\times$ 中的点正是两列正交且等长非零的矩阵。

## 一　球面坐标与整取向

取一枚实单位向量 $x_0$，将 $x_0^\perp$ 中的单位球面 $\mathbb S^N$ 送到
$$
          y\longmapsto x_0+\sqrt{-1}y\in\mathcal C^\times.
$$
$\zeta$ 在该球面上取值为 $\pm1$，以后选取值为一的定向。事实上 $P$ 的逆锥为 $(b,-\sqrt{-1}b)$，其点实部为 $(u,v)$ 时虚部恰为 $(v,-u)$。所以只交一点，且横截。球面的切向量全是纯虚向量，逆锥不含非零纯虚向量。

同时缩放两列，$\mathcal C^\times$ 形变收缩到正交二标架流形。第一列给出在 $\mathbb S^{N+1}$ 上纤维为 $\mathbb S^N$ 的球丛。它有截面 $x\mapsto (x,Jx)$，$J(u,v)=(v,-u)$。由同伦长正合列，$\mathcal C^\times$ 为 $(N-1)$ 连通，且以上固定第一列球面在 $\pi_N$ 上诱导同构。

因此对任意实维至多 $N$ 的有限胞腔复形 $K$，有双射
$$
              [K,\mathcal C^\times]\longrightarrow H^N(K,\mathbb Z),
                       \qquad F\longmapsto F^*\zeta .
$$
这里用到最初一级胞腔障碍。展开说，可先把 $(N-1)$ 骨架映成一点，再在各 $N$ 胞腔记录相对边界的整数。允许改变 $(N-1)$ 胞腔上压到点的同伦，恰允许加上任意整上边界。因为较低同伦群为零，任意两映射间的同伦在 $(N-2)$ 骨架上可先作这种归零。余下各 $(N-1)$ 胞腔的同伦由 $\pi_N$ 给定，它们延过 $N$ 胞腔柱的障碍正为两张整表之差减去相应上边界。上面取向保证读到的是 $\zeta$。特别地，每一类有一份**固定第一列、第二列单位长**的代表。

## 二　同伦内的一致逼近保持全局方程

若 $w:A\to\mathcal C$ 正则且在 $j(K)$ 上不为零，$F:K\to\mathcal C^\times$ 连续并同伦于 $wj$，则存在正则矩阵
$$
                       G_\nu:A\to SO(N+2,\mathbb C)
$$
使 $(G_\nu w)j$ 一致趋于 $F$。这些新解有与 $w$ 完全相同的公共零概形。

取紧同伦 $H:K\times[0,1]\to\mathcal C^\times$，从 $wj$ 到 $F$。在同伦上两相近位置 $z,z'$，取 $u=\bar z/(z\cdot\bar z)$。则 $z\cdot u=1$，$z'\cdot u$ 一致接近一，三者均各自迷向。令
$$
         R_v a=a-2v\frac{v\cdot a}{v\cdot v}.
$$
矩阵 $R_{z'-u}R_{z-u}$ 把 $z$ 先送到 $u$ 再送到 $z'$，是特殊正交群的元素，且随 $z'\to z$ 一致趋于恒等。把时间等分得足够细，遂将整个变动写成有限个一致邻近恒等的连续 $SO$ 值函数的逐次作用。

用三枚互异指标 $i,j,k$，取 $v=e_i\pm\sqrt{-1}e_k$。斜矩阵 $v e_j^t-e_jv^t$ 三次方为零，且由正负两式相加得到标准斜矩阵的两倍。故可从这些矩阵中选出 $\mathfrak{so}_{N+2}$ 的一组基 $B_l$。固定顺序的乘积
$$
                  (t_l)\longmapsto\prod_l \exp(t_l B_l)
$$
是多项式，在零点的微分同构，因而给恒等附近的复解析坐标。对每个小步用这组坐标，把有限个连续标量函数以 IV 中的正则函数一致逼近，再取同一多项式乘积。把各步复合即可。每个矩阵在 $A$ 上全域可逆，所以生成各分量的理想也保持不变。

## 三　阈值

对任意 $\theta\in H^N(X,\mathbb Z)$，取一份 $F_\theta=x_0+\sqrt{-1}y_\theta$ 如第一节，表示 $\iota^*\theta$，其中 $y_\theta:K\to\mathbb S^N$。置
$$
   E(\theta)=\inf\left\{\|wj-F_\theta\|_\infty\mid
        w:A\to\mathcal C\ \text{正则},\quad
        B_w\cap j(K)=\varnothing\right\}.
$$
则有
$$
 \boxed{\quad E(\theta)=
       \begin{cases}
           0,&\theta\in\mathcal A^p_{\mathbb Z}(X),\\
           1,&\theta\notin\mathcal A^p_{\mathbb Z}(X).
       \end{cases} \quad}                                        \tag{1}
$$

若 $\theta$ 整代数，IV (2) 给一份同伦类相同的全局解，第二节给一致逼近。反向，若一份允许解满足 $\|wj-F_\theta\|_\infty\le1$，则
$$
                F_\theta+t(wj-F_\theta)
$$
在 $0\le t<1$ 时的最小奇异值至少 $1-t$，在 $t=1$ 时仍满列秩。故沿实满秩标架作 Gram–Schmidt 得同伦，端点的正缩放不改同伦类。由 IV (2) 和骨架单射知 $\theta$ 整代数。任意小非零常值解使误差趋于一，故余下情形的下确界确为一，且此时没有解取到该值。若允许出现零点，零解即可取到一，但所有误差严格小于一的解仍无零点。

以上论证还表明，可在 (1) 同时要求 $\operatorname{codim}_A B_w\ge p+1$。若 $\theta$ 为有理霍奇类，选整倍提升后再允许任意正整数倍，因整上同调的挠子群有限，所得下确界为零恰当原类有理代数。所有这些误差均在**固定骨架**上测量，每一倍的 $F$ 可任意选取符合上述要求的代表。

这个结论从一份已给的整代数类出发构造了同一类内的全局逼近。它没有从 $(p,p)$ 条件本身得到起始的全局精确解。若仅把二次方程也按一致范数逼近，逐个坐标套用 Stone–Weierstrass 对任意拓扑类都可以做到，因而不能作为代数实现。
