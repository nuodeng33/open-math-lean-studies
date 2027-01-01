# 允许不同项在不同位置支付次数时，每个斜率组合要单独覆盖

[第 70 份](./70-slope-cost.zh.md)处理统一总次数。现在给真正允许选择不同结构的版本。各因子都在最高次，因而不需要将非闭形式先映入上同调。所有结论均为工作手证。

取固定的有限个[第 68 份](./68-frobenius-control.zh.md)的图 $U_i$，相同的 $R,E,\ell,Q=\ell^b$，维数 $n_i\ge1$。每份有相对好紧化。记
$$
    X^\circ=\prod_i U_i,\qquad n=\sum_i n_i,\qquad
    H_i=H_{\rm MW}^{n_i}(U_{i,0}),\qquad H=\bigotimes_i H_i .
$$
下标 $0$ 指特殊纤维。按代数 de Rham 比较和 Künneth，$H$ 是 $X^\circ$ 的最高次群。设 $\omega$ 是整多项式闭顶形式，$u=[\omega]\ne0$。

对每份 $H_i$ 按 $\Phi_i$ 的特征值赋值作斜率分解。即使没有在 $E$ 上分裂，按相同赋值分组仍在 $E$ 上定义。对一组斜率 $\lambda=(\lambda_i)_i$，记 $u_\lambda$ 为对应张量直和项的投影。令
$$
   \mathcal T=\{\lambda:u_\lambda\ne0\},\qquad
   a_i(\lambda)=n_i-\lambda_i\ge0 .
$$
只用有限个 $a_i$。非负性由第 70 份同一收缩论证得到。

## 1　频率分开以后的下界

一份次数表 $t=(t_i)$ 表示每槽的次数同时不超过 $t_i$。允许 $\beta=\sum_{t\in\mathcal B}\beta_t$，每项为整多项式 $(n-1)$ 形式，分别适用给定的表。表数和表中各项均可随 $m$ 改变。假设固定 $h\ge0$，有
$$
                \ell^h\omega\equiv d\beta\bmod\ell^m.
$$
则存在与全部表、项数及 $m$ 无关的 $c>0$，使
$$
     \boxed{\quad
       \forall\lambda\in\mathcal T,\qquad
        \max_{t\in\mathcal B}\prod_i(1+t_i)^{a_i(\lambda)}
                                    \ge c\,\ell^m .\quad}          \tag{1}
$$
假设表非空，允许加入一张零表。

先说明一个整格问题。按第 68 份每一槽的 $A_{i,r}$，有
$$
      \big(\sum_t\bigotimes_i A_{i,r_{ti}}\big)
                   \cap\ell^m\bigotimes_i A_i
           =\ell^m\big(\sum_t\bigotimes_i A_{i,r_{ti}}\big).
$$
确实，每一槽的相邻有限自由格饱和，商是自由模。逐层补基得整个 $A_i$ 的一组适配基。张量基中，每份表取一批基向量的张成，全部表相加仍是取基向量子集。先按固定比例把原输入和 $\omega$ 的次数放宽到这种格内，$d$ 只增加每个方向的固定费用。于是
$$
                  \rho=(\ell^h\omega-d\beta)/\ell^m
$$
仍是按原表分开的整顶形式之和，各槽次数至多 $C(1+t_i)$。没有假设每个差项可分别被 $\ell^m$ 整除。

一份表中，每个张量项都由各槽顶形式组成。对第 $i$ 槽选最小 $k_i\ge0$ 使 $Q^{k_i}\ge C'(1+t_i)$。先按第 68 份 (5) 对该槽作 $V_i^{k_i}$，再投往 $\lambda_i$ 的斜率片，所得坐标有统一分母。还原时按第 70 份的 Jordan 块论证，最多损失 $b a_i(\lambda)k_i+O(1)$ 位。于是整张表对 $\lambda$ 的贡献，各坐标赋值至少为
$$
                 -\sum_i a_i(\lambda)\log_\ell(1+t_i)-O(1).
$$
非阿基米德不等式使求和时只看最坏的一张表。左边的 $\lambda$ 坐标等于 $\ell^{h-m}u_\lambda$，这就给出 (1)。

## 2　允许增长的槽集合

一份结构选一个非空槽集 $S$。在 $S$ 上容许次数至多 $T$，其它槽至多固定 $B$。选定有限个这样的集合 $\mathcal S$，允许各结构输出相加，定义
$$
      s(\mathcal S)=\min_{\lambda\in\mathcal T}
            \max_{S\in\mathcal S}\sum_{i\in S}a_i(\lambda) .
$$
若 $s(\mathcal S)=0$，充分高精度下无解。若 $s(\mathcal S)\ge1$，取一次充分大的 $h,B$，所有方案中最小的 $1+T$ 满足
$$
          \boxed{\quad 1+T_{\min}\asymp
                            \ell^{m/s(\mathcal S)} .\quad}          \tag{2}
$$
下界由 (1) 的同一个最差组合得到，不需要 $h,B$ 充分大。

正向先将 $u$ 在每个斜率张量片上按固定基拆成简单张量，基可以用代数多项式顶形式表示，因为有好紧化比较。对每项取一个最大化内和式的 $S$。在 $U_S=\prod_{i\in S}U_i$ 这一部分应用第 70 份，$\Phi_S$ 为各槽弗罗贝尼乌斯的张量积，故 $\lambda_S=\sum_{i\in S}\lambda_i$，该项在 $S$ 上的差正是 $\sum_{i\in S}a_i$。图的写法可直接取各个 $y_i$ 的幂基的积，不必强作单生成。第 68 份的 $y$ 基变换是各份矩阵的张量积，底分母取所有 $D_i$ 的积，第 69 份仍用全部生成元即可。

在 $U_S$ 上求得的原函数乘其余槽的固定顶形式，按槽次序调符号，即是整项的所需近似。固定有限个系数及各项所需的固定分母由同一份 $h$ 吸收。所有基展开对应的顶形式之和与 $\omega$ 相差一份代数恰当式，由仿射 de Rham 比较给出。一次性清分母，并入任一结构的固定费用即可。由此有 (2)。这依赖各槽不同的斜率，而不只是总斜率。
