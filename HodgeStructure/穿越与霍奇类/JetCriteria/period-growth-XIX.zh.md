# 周期与大球十九　数值平凡的垂直类有两种独立来源

沿[第十七](./period-growth-XVII.zh.md)、[十八](./period-growth-XVIII.zh.md)两份。K3 部分不需要阿贝尔簇一支引用的 CM 霍奇猜想预印本。记 $n_l=l\dim X_s$，令
$$
 K_l^p=E^{l,p}(H_s^{l,p})\cap
  \left\{z\in\operatorname{Alg}^{p+1}(Z_l):
           \int_{Z_l}z\,\operatorname{Alg}^{n_l-p}(Z_l)=0\right\}.
$$
这些是 Betti 同调里的有理子空间，故非零元自动是一个数值平凡而同调非零的实际有理代数循环的类。这里检验的只是特定纤维的推前部分。

**精确公式。** 对同一 $s,t,u$，所有 $l,p$ 都有
$$
 \begin{aligned}
           K_l^p&\simeq H_s^{l,p}/A_u^{l,p},\\
     0\longrightarrow A_s^{l,p}/A_u^{l,p}
        &\longrightarrow K_l^p\longrightarrow H_s^{l,p}/A_s^{l,p}
                                       \longrightarrow 0 .          \tag{1}
 \end{aligned}
$$
第一份误差由原点已有、却没有在所用参数上保持的实际代数类贡献；第二份才是原点的霍奇猜想缺口。两个空间的维数相加正好是 $K_l^p$ 的维数。两者不能先验合并成第二份。

## 一　纤维上的代数配对满秩

给每张 K3 及其幂，或每张阿贝尔簇及其幂，取相应极化 $H$。阿贝尔簇的各个位置都取相同极化再相加，K3 同样。说明 Lefschetz 降算子在这些纤维上有实际代数对应。

K3 记极化为 $h$。在单份上用
$$
                \frac{2}{\int h^2}(h\boxtimes1+1\boxtimes h).
$$
它在 $h^2,h,1$ 上依次给 $2h,2,0$，并杀本原二次。各份的和即是总升算子的 Lefschetz 配对降算子。

阿贝尔簇 $Y$（可已是一份积）写维数 $b$，用加法 $\mu:Y^2\to Y$ 取
$$
            \alpha\longmapsto
         \frac{b}{\int_Y H^b}(\operatorname{pr}_2)_*
                   (\operatorname{pr}_1^*H^{b-1}\cdot\mu^*\alpha).
$$
在一次取辛基使 $H=\sum e_i\wedge f_i$。该操作只取加法外积的第一位置次数二项，在 $e_i\wedge f_i$ 上积分的归一系数为一，在其它不同的基对上为零。因此在外代数上恰逐对收缩 $e_i,f_i$，含通常外积换序号。这是降算子。

由此各次代数类空间受升降算子共同保持，Lefschetz 分解的各分量和相反位置也在代数类中。具体地，若 $x=\sum_j H^j x_j$ 在 $2p$ 次，其中 $x_j$ 为本原 $2(p-j)$ 次，升后降或降后升在这些位置的特征数逐项不同。用降后升的顺序，即先降再升，其数为 $j(n_l-2p+j+1)$，在允许范围严格递增。插值后将各项降到底再升到互补次，全用实际代数对应。

换言之，对某一固定的极化，给
$$
                   S_{l,p}(x)=
              \sum_j(-1)^{p-j}H^{n_l-2p+j}x_j .
$$
则 $(x,y)_H=\int x\,S_{l,p}(y)$ 是霍奇空间上的正定有理对称型，按 Hodge–Riemann 关系即知。该算子将各纤维的 $A^p$ 同构送至 $A^{n_l-p}$，逆也用降后升的相同构造。在本批的平行比较中 $S_{l,p}$ 相合，因为 Lefschetz 分解由平行的相对极化及杯积决定。尤其两张纤维上数值与同调一致；没有这样断言总空间。

## 二　刻画两类差额

在标记下把 $H_u^{l,p}=H_s^{l,p}$ 简记为 $H^p$。对任一 $x\in H^p$，有
$$
      \int_{Z_l} E^{l,p}(x)\,z
               =\int_{X_s^l} x\,j_s^*z
                  \qquad (z\in\operatorname{Alg}^{n_l-p}(Z_l)).
$$
按第十七份 (1)，右边的测试恰遍历 $A_u^{l,n_l-p}$。由上节正定性，$K_l^p$ 就是
$$
                  E^{l,p}\big((A_u^{l,p})^{\perp_H}\big).
$$
将一个 $x$ 减去它到 $A_u^{l,p}$ 的正交投影再施 $E^{l,p}$，得到 (1) 第一同构。再用
$$
    (A_u^{l,p})^{\perp_H}
        =\big(A_s^{l,p}\cap(A_u^{l,p})^{\perp_H}\big)
           \oplus (A_s^{l,p})^{\perp_H}
$$
及第二个正交分量同 $H_s^{l,p}/A_s^{l,p}$ 的识别，即得正合式。第一块由 $s$ 上实际代数循环推前即可取得；两块都可以从 $t$ 的实际代数循环取得。这个判断用的是同一张曲线及任意保留开部的光滑射影紧化。

## 三　与已有阿贝尔概形结果的范围比较

[Tankeev，2008，Izv. Math. 72(4)，817–844 的摘要](https://www.mathnet.ru/php/archive.phtml?jrnid=im&option_lang=eng&paperid=753&wshow=paper)陈述了光滑射影曲线上阿贝尔概形的 Weil 通用几何纤维满足霍奇猜想时总空间的数值与同调一致，以及全复阿贝尔簇霍奇猜想同该类阿贝尔概形全部满足标准猜想 B 的等价。

本构造保留指定纤维，只要求在一条开曲线上光滑，边界允许退化，解消后只检测 (1) 中的垂直部分。用到的 CM 纤维是取得实际代表的特殊点，未将它认作 Weil 通用几何纤维。本份也没有从上述摘要推断任意这种紧化都满足标准猜想 D。对 K3 所用端点则由第十二份给出。
