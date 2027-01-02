# 432　一个低秩对象的跳点若张成足够多独立方向，卷积群不能分成多个简单因子

沿 [431](./431-jump-rank.md) 的假设。若
$$
                      s-1>r^2+1,                           \tag{1}
$$
则 $\mathfrak l$ 是简单李代数。

## 一　整条因子轨道读取一次

因 $G^0$ 作用不可约，写
$$
      \mathfrak l=\bigoplus_{i}\mathfrak l_i,\qquad
            V\simeq\bigotimes_i V_i
             \quad\text{作为 }\mathfrak l\text{ 表示}.
$$
各 $\mathfrak l_i$ 简单，$V_i$ 不可约且非平凡。由 431 的李代数维数下界至少有一项。允许 $G$ 置换简单因子，按整个 $G$ 的轨道 $I$ 记每轨道因子数 $b_I$，其中每份维数 $n_I=\dim V_i\ge2$。$d=\prod_I n_I^{b_I}$。

取
$$
 B_I=\bigoplus_{i\in I}\operatorname{End}^0(V_i)
                         \subseteq\operatorname{End}^0(V),
$$
每项在其它位置取恒等。这里不用各 $V_i$ 单独来自对象。确实 $\operatorname{End}(V_i)$ 在全端同态代数中是对所有其它简单理想作用的共同中心化子，由不可约性和张积分解即知。共轭按简单因子置换这些代数，取无迹部分仍保持，故 $B_I$ 是一份实际 $G$ 表示。各 $B_I$ 之和含 $\mathfrak l$，由 [431](./431-jump-rank.md)，
$$
                 r_I=r(B_I)\ge1,\qquad
                  \sum_I r_I\ge s-1 .                              \tag{2}
$$
每个第一项下界因为没有点层。

## 二　二次型比较

对 $X\in\mathfrak l_i$，在 $V$ 上的二次迹等于在 $V_i$ 上的二次迹乘 $d/n_I$，在 $B_I$ 上的二次迹则乘 $2n_I$。后一个式子用 $V_i\otimes V_i^\vee$ 展开，因 $\operatorname{Tr}_{V_i}(X)=0$。其余简单因子之间、简单因子与中心之间都没有交叉项，理由同前。中心上的二次项由行列式给出。因此对整个 $\mathfrak g$ 用 [430](./430-rank-trace.md) 的共同线性泛函得
$$
                     2r=\sum_I \frac d{n_I^2} r_I .                  \tag{3}
$$
这里无需再除以轨道长度。一枚简单因子上的二次型在 $B_I$ 内只对同一位置有贡献。行列式对象的一般秩为零，因为它同其逆卷积为单位，两份一般秩均非负，由秩乘积式即知。

## 三　排除两个及以上的简单因子

若只有一个轨道而因子数至少二，则 $d/n_I^2\ge1$，由 (2)(3) 即得 $2r\ge s-1$。若有至少两个轨道，令 $a_I=d/n_I^2$，则对 $I\ne J$ 有 $a_I a_J\ge1$。任选一个 $I$，
$$
 r^2\ \ge\ a_I r_I \sum_{J\ne I}a_J r_J
        \ \ge\ r_I\sum_{J\ne I} r_J
        \ \ge\ \sum_J r_J-1
        \ \ge\ s-2 .
$$
中间一步只用两枚正整数的积不小于其和减一。两种情形都矛盾。这里 $2r\le r^2+1$，故首种矛盾也由 (1) 保证。
