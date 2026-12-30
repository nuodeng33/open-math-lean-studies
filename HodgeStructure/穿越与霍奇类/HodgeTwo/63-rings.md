# 63　含往返箭头时，二次关系有一份可直接取迹的矩阵形式

本篇与下一篇只考察 [61 式 (1)](./61-chern.md) 在 [60](./60-cycles.md) 中的那份特定输入。证明即使放开一切有向环，**这份输入也不能用无不变子空间判据**。这并不排除上三角扩张后另行选择斜率，也不排除其它分次。

## 1　以对角为中心

写 $P_0=G_D,\ P_1=G_{D'}$。在第一侧作用 [58 式 (2)](./58-double-plane.md) 中的等价 $\Phi_{U^\vee}[1]$。U 为对称等价核，故其逆等价由 $U^\vee[2]$ 给出。于是 U 变为
$$
                    K=\mathcal O_\Delta[-1].
$$
四种外积变为
$$
            E_{ij}=P_i^\vee\boxtimes P_j,\qquad i,j\in\{0,1\}.
$$
换过标号后，记 $E_{ij}$ 的重数空间为 $M_{ji}$，每个八维，K 的重数为一。这里仅使用等价来计算 Ext 的结合代数，不在变换后定义稳定性或要求交换作用仍是朴素交换。

记 $V_{ij}=\operatorname{Ext}^1(P_i,P_j)$，$i\ne j$ 时三维，两方向由 Serre 配对互为对偶，$V_{ii}=0$。每个 $P_i$ 的零、二次自 Ext 各一维，记 $\omega_i$ 为迹一的二次类。对相反方向的 a、b 有
$$
                    ba=\langle b,a\rangle\omega_i,\qquad
                    ab=-\langle b,a\rangle\omega_j.
\tag{1}
$$
这里与下文乘法均为右先左后。

## 2　固定入口、出口和符号

K 与 $E_{ii}$ 之间两个方向的一次箭头分别对应
$$
   \eta_i\in \operatorname{Ext}^2(\mathcal O_\Delta,E_{ii}),\qquad
   \varepsilon_i\in\operatorname{Hom}(E_{ii},\mathcal O_\Delta).
$$
取 $\varepsilon_i$ 为评价。第一空间由对角嵌入的对偶性是一维，取 $\eta_i$ 在 Serre 对偶下与 $\varepsilon_i(1\boxtimes\omega_i)$ 配为一。后者由普通拉回伴随对应于 $\omega_i$，故非零。两次移位的复合从 $E_{ii}$ 回到外积时就是 $\eta_j\varepsilon_i$，可直接把原 Hom 复形改作移位复形来选这两个箭头。

于是
$$
                \eta_i\varepsilon_i
        =\omega_i^\vee\boxtimes1+1\boxtimes\omega_i .
\tag{2}
$$
事实上 Künneth 只给这两个方向，分别在另一方向上用迹配对。乘积空间的迹由两侧迹乘积给出，二次类的对偶没有奇次符号，且
$\varepsilon_i(\omega_i^\vee\boxtimes1)=\varepsilon_i(1\boxtimes\omega_i)$，故系数均为一。统一选择两侧同一份体积形式及乘积体积。

对 $a:i\to j$ 为一次 Ext 类，有
$$
 \begin{split}
   \varepsilon_j(1\boxtimes a)&=\varepsilon_i(a^\vee\boxtimes1)
                   \quad\text{在相应的 }E_{ji}\text{ 上},\\
   (1\boxtimes a)\eta_i&=(a^\vee\boxtimes1)\eta_j .
 \end{split}
\tag{3}
$$
第一式是分次对偶定义。第二式与全部
$\varepsilon_i(1\boxtimes b)=\varepsilon_j(b^\vee\boxtimes1)$
配对即可，因为这些 b 给出完整的对偶空间。左侧得 $\operatorname{tr}(ba)$，右侧得 $-\operatorname{tr}(ab)$，负号来自 $b^\vee a^\vee=-(ab)^\vee$，两者由 (1) 相同。

若 $\{a_k\}$ 是 $V_{ij}$ 的基，$\{b_k\}$ 满足 $\langle b_l,a_k\rangle=\delta_{lk}$，则
$$
         \eta_j\varepsilon_i=-\sum_k b_k^\vee\boxtimes a_k .
\tag{4}
$$
确实，左乘 $1\boxtimes b_l$。由 (3)、(2) 左边是 $b_l^\vee\boxtimes\omega_i$。右边也一样，因为跨槽两个一次类相遇有负号。这些左乘完全确定所在的 Künneth 块。反向公式把右侧改成 $+\sum a_k^\vee\boxtimes b_k$，因为两组基反过来使用时由 (1) 多一个负号。

## 3　矩阵关系

在重数空间直和 $\mathcal M=\bigoplus M_{ji}$ 上用零延拓写所有矩阵。一次箭头分成四种。

* $I_i:\mathbb C\to M_{ii}$ 与 $J_i:M_{ii}\to\mathbb C$ 分别乘以 $\eta_i,\varepsilon_i$。
* 左矩 $L_a:M_{ih}\to M_{jh}$ 乘以 $1\boxtimes a$，右矩 $R_a:M_{hj}\to M_{hi}$ 乘以 $-a^\vee\boxtimes1$。这里 $a:i\to j$ 遍历所选基，两种方向都取，h 遍历两个位置。

由 (3)、(4)，一次数据的平方若为零，则
$$
 \begin{aligned}
       L_a I_i&=R_a I_j,& J_j L_a&=J_i R_a ,\\
       [L_{a_k},R_{b_l}]&=\delta_{kl} I_j J_i ,&
       [L_{b_l},R_{a_k}]&=-\delta_{kl} I_i J_j .
 \end{aligned}
\tag{5}
$$
同方向的左右矩交换。第二行仅使用不同点的两种箭头，跨位复合时 $1\boxtimes a$ 越过 $-b^\vee\boxtimes 1$ 的符号转成正。以后把 $a_k,b_k$ 当作相互对偶的两组**形式字母**，矩阵按字母线性延拓。

固定右槽 h 后，由 (2) 与左矩的二阶关系，还得
$$
  \left.\sum_k L_{b_k}L_{a_k}\right|_{M_{ih}}=-[i=h] I_iJ_i,\qquad
  \left.\sum_k L_{a_k}L_{b_k}\right|_{M_{jh}}= [j=h] I_jJ_j .
\tag{6}
$$
指示符为零时右边表示零算子。对同一个 h，把两式分别取迹，左边总相同，故
$$
                                J_i I_i=0\qquad (i=0,1).
\tag{7}
$$
不使用 K 的二阶关系，也不施加额外的同调方程。下一篇只用 (5)–(7) 给出阻碍。
