# 全部非负次数预算有同一份最优载体

固定 $X$ 上一份很充足类 $H$。对同一次数的一批原簇目标 $\mathcal T\subset H^{2a}(X,\Gamma)$，令
$$
 d_H(\mathcal T)=\min\{\deg_H B:\, B\text{ 为余维 }a\text{ 的有效整循环},\
                                  |B|\text{ 支撑全部 }\mathcal T\}.
$$
没有载体时取无穷。零目标可用零循环。次数为非负整数，非空即取到极小值，最小值处可忽略重复重数。

取[同时实现问题](./07-effective.md)中的 $\mathcal L$，先不指定 $\beta$。若有输入不具备必要分解，则没有共同载体。其余情况下，对有效载体 $Z$ 记录每一个混合次数
$$
       C_r(Z)=\int_{X\times J}[Z]\smile H^{D-p+r}\smile\theta^{[g-r]},
                      \qquad r\in I_p .
$$

**精确预算。** 全部可行的次数向量构成对应的笛卡尔积
$$
 \left\{(C_r(Z))_r:\, |Z|\text{ 支撑 }\mathcal L\right\}
    =\prod_{r\in I_p}
        \left\{\binom gr\deg_H B:\, |B|\text{ 支撑 }\mathcal L_r,\
                         B\text{ 是余维 }p-r\text{ 的有效整循环}\right\}.
$$
特别，存在载体时逐坐标最小向量本身就可行，它的第 $r$ 项恰为 $\binom gr d_H(\mathcal L_r)$。

事实上[上一份](./07-effective.md)已经对每份有效类及其共同支撑完成了分解和反构造。取混合次数只读出
$$
       C_r(Z)=\deg_H B_r\int_J\theta^{[r]}\smile\theta^{[g-r]}
                       =\binom gr\deg_H B_r.
$$
因此无需在不同权重下重新挑一份高维载体。在各层选一次最小共同支撑，构造 $\sum_r B_r\times W_{g-r}$，它对所有逐坐标单调的价格都最优。

例如对积极化 $H+\lambda\theta$，$\lambda$ 为正整数，最小次数为
$$
 \sum_{r\in I_p}\binom{D+g-p}{D-p+r}
          \lambda^{g-r}(g-r)!\binom gr\,d_H(\mathcal L_r).
$$

把任意复杂有效载体换成 (2) 型载体，保留全部同调类和支撑能力。因而在这个模型中，反复允许更复杂的混合几何不会进一步降低上述费用。即使只给出一批相互耦合的目标，各层投影的共同支撑费用也不能改为逐一目标的最小费用。这个结论依赖雅可比上存在所有极化除幂的实际有效代表，不能从整辛格的形式运算单独得到。
