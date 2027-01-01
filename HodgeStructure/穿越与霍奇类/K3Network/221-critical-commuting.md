# 参数作用的替换与标量平方根不能保交换修正

令 $X$ 任意光滑连通复射影，$m=aj,\ a\ge2,\ j\ge1$，$P$ 是 $X[w]/w^m$ 上的实际丛，$S,F$ 是两枚可交换自同态，$S^a=0$ 于整个第 $m$ 层。

第一节另证主册 1352 的临界消失，进一步比较两套核像商本身，并在第二节用于 220 的实际标量平方根。

**已知输入的另一证法。** 若 $F$ 幂零，则对每个 $p\ge1$ 都有
$$
                     [w^j] C_p(P,SF)=0 .                           \tag{1}
$$
这里要求 $S^a=0$，仅假设 $(SF)^a=0$ 时不能这样推。公式不用 $F$ 的幂零指数上界，也不要求核像是子丛。

## 一　在同一对核像商上改变参数作用

使用 [PeriodTest 第 154 份](../PeriodTest/154-two-quotients.md) 的两份核像商公式。把 $P$ 忘至 $X$，仍记 $P$。令 $c,d$ 为两个不同的 $a$ 次单位根，在 $P[\lambda]$ 上置
$$
     L_+=w^j-c\lambda S,\qquad L_-=w^j-d\lambda S,\qquad
     \mathcal M=\ker(L_+L_-),\qquad
     \mathcal J_\pm=\ker L_\mp / L_\pm \mathcal M .
$$
按上述公式，$\mathcal J_\pm$ 支撑在有限个非零参数的加厚，忘掉 $\lambda$ 得 $X$ 上相干层。以 $\mathcal J_{\pm,b}$ 记其广义特征值 $b$ 部分，则
$$
       [w^j] C_p(P,S)=\frac1{j(c-d)}
        \sum_{b\ne0} b^{-1}
          \left(\operatorname{ch}_p(\mathcal J_{+,b})
                           -\operatorname{ch}_p(\mathcal J_{-,b})\right).
$$

取 $A=1+F$，令 $S'=SA$，则 $(S')^a=0$。在忘掉参数的 $X$ 上用如下同构比较两套公式
$$
             \Theta:P[\lambda]\to P[\lambda],\qquad
           \sum_n\lambda^n x_n\longmapsto
                       \sum_n\lambda^n A^n x_n .
$$
逆箭头用 $A^{-1}$。它不是 $\lambda$ 线性的，准确关系是
$$
               \Theta\lambda=\lambda A\Theta,\qquad
               \Theta L_\pm=L'_\pm\Theta .
$$
这些恒等式由 $[S,F]=[w,F]=0$ 给出。因此它传递两份核像商的全部 $X$ 层，$S$ 侧的参数作用在 $S'$ 侧变成 $\lambda A$。

$F$ 与两套箭头都交换，所以在两侧的商层上都仍为一枚幂零自同态。$\lambda A-\lambda=\lambda F$ 是一枚与 $\lambda$ 交换的幂零元，故 $\lambda A$ 与 $\lambda$ 有相同的广义特征子层。具体把任意 $b$ 的广义特征空间写成充分高次幂的核，用二项式定理双向包含即可。因此对每个 $b$ 有
$$
                    \mathcal J_{\pm,b}\simeq
                               \mathcal J'_{\pm,b}
                 \qquad\text{作为 }X\text{ 上的相干层}.
$$
核像商公式给 $[w^j]C_p(P,S')=[w^j]C_p(P,S)$，由迹的线性即得 (1)。

更一般地，对任一固定 $S$，有限维代数
$$
           \mathcal A=\{B\in\operatorname{End}(P):[B,S]=0\}
$$
中 $\operatorname{End}(P)$ 取整份厚层上的同态。其上的映射 $B\mapsto [w^j]C_p(P,SB)$ 只依赖于其半单商中每个单块的迹。
 Jacobson 根基由 (1) 消失，交换子由 Atiyah 类的自然性与循环迹消失，余下用复数域上的矩阵代数即可。也可直接按 $B$ 的广义特征丛分解，逐项用 (1)，便只剩各个特征值乘 $S$ 在相应丛上的临界读数。

## 二　标量平方根的修正不能保留额外交换性

用 [220](./220-shift-root.md) 的 $Q,T,F$，取 $m=2h$，$e\ne0$。则不存在全局自同态 $T'$ 同时满足
$$
          (T')^2=0,\qquad T'\equiv T\pmod{w^h},\qquad [T',F]=0 .
$$
否则写 $T'=T+w^h D$，$D$ 在 $Q_h$ 上有定义，且由最后一式 $D$ 同 $F_h$ 交换。故
$$
       [w^h]C_p(Q,T'F)
          =e+C_p(Q_1,D_1 F_1)=e .
$$
第二项为零只因 $D_1 F_1$ 是普通丛的幂零自同态。另一方面由 (1)，左边必为零，矛盾。此处不需要 $F_1$ 的常值 Jordan 形状，所以 $h=d+1$ 的构造也适用。

这给出一个实质限制。即便 $e$ 已是非零的代数类，给 $T$ 作保留 $F$ 的全局平方零修正也不可能。对极一般双平面行列式，仍可直接修正 $U=TF$，即使修正后不再能拆成两个有上述关系的因子。禁止的是对因子 $T$ 的那种保交换修正。暂未得出 $U$ 整体的全局修正。
