# 保留欧拉函数的常数项。单侧最高外幂的紧支撑与普通卷积完全相同

接 [185](./sum-k3-ratio.md) 和 [187](./sum-k3-critical.md)。本页的乘法坐标一律取正向，另除掉一个固定数。对左边用
$$
             g_\lambda:X_\lambda^N\longrightarrow\mathbb G_m,\qquad
             (x_i)\longmapsto\frac{\prod_i(u_i-\lambda)}{\Phi(\lambda)}.
$$
对右边同样定义 $g_\mu$，故两点支撑正是 $g_\lambda=g_\mu$。每侧使用分配给它的特征 $\chi_+,\chi_-$，即各槽四阶作用分别取 $\mathrm i,-\mathrm i$，各侧 $N$ 个槽内置换取符号。以下无需两参数代数独立。

**手证。** 对任一 $\nu=\lambda,\mu$ 及任一侧，紧支撑到普通的箭头
$$
        (Rg_{\nu!}\mathbb C[2N])_{\chi_\pm}
                 \longrightarrow (Rg_{\nu*}\mathbb C[2N])_{\chi_\pm}
\tag{1}
$$
是同构。两侧均是同一个单纯反常层，记 $P_{\nu,\pm}$。它只在 $t=1$ 有内部奇点；其余是秩 $R$ 的局部系统 $L_{\nu,\pm}$ 移位一。在零端有一枚完整的 $-1$ 特征值 Jordan 块，长度 $R$；无穷端谱在 $\{\mathrm i,-\mathrm i\}$，每个出现的特征值只有一枚块。$t=1$ 的单值与单位差恰为秩一。

## 一　所有外幂的常数项，乃至无投影的各种混合幂

一般地，用 W1534 的几何来源半单反常层 $A$，无可忽略因子，乘法群上一般秩 $h$，欧拉数 $r>0$。沿 W1525，欧拉函数是
$$
                f=-h+\sum_a m_a {\bf1}_a,\qquad
                       \sum m_a=r .
$$
这次**保留常数**。沿乘法作紧支撑欧拉积分，常数函数 $U=\mathbf1_{\mathbb G_m}$ 满足 $U^2=0$、$U{\bf1}_a=U$。沿 $x\mapsto x^j$ 推前，常数部分变为 $-jh U$。所以 W1525 的置换分循环公式在取模常数之前给出精确式
$$
        \sum_{n\ge0} z^n\chi_{\rm stalk}
                 \left((R\mathrm{mult}_! A^{\boxtimes n})^{\rm sgn}\right)
         =
            \left(1-\frac{hz}{1+z}U\right)
                    \prod_a(1+z{\bf1}_a)^{m_a}.
\tag{2}
$$
乘法单位是 $\mathbf1_{\{1\}}$。确实指数中的常数部分为
$-h U\sum_{j>0}(-1)^{j-1}z^j$，平方已零。故 $n$ 次外幂的常数系数为 $-h\binom{r-1}{n-1}$。

其实不加投影时，对有限列表 $A_i$，参数 $h_i,r_i$，直接将各 $f_i$ 相乘，一般秩为
$$
                         \sum_i h_i\prod_{j\ne i}r_j .
\tag{3}
$$
这里所列混合紧支撑直像已是反常层，用 W361 的所有扭后集中性、仿射正合性及 Künneth 即得。因此常数项取负就给一般秩，不存在别的上同调层互相抵消。对普通直像同理，或改用各自的 Verdier 对偶。

## 二　所有输入的零端谱与所有无穷端的逆谱不交时

对整个列表允许重复，但要求
$$
       \bigcup_i\operatorname{Spec}(T_{i,0})^{-1}
          \quad\text{与}\quad
       \bigcup_i\operatorname{Spec}(T_{i,\infty})
               \quad\text{不相交}.
\tag{4}
$$
则任意有序混合乘积直像的紧支撑至普通箭头是同构。这已包含所有相同槽的任意置换投影。

按平行 K3 [362](../K3Network/362-mellin-lattices.md) 第三节，比较像的双端格指数来自各列表的张量，指数逐个相加。对固定 $\alpha$，所有输入的相关指数只能同号或零，由 (4) 即知。因此所有张量指数的正部之和，正好等于
$$
            \sum_i\mathrm{mult}(T_{i,\infty},\alpha)
                                      \prod_{j\ne i}r_j .
$$

重数取广义特征空间维数。对全部 $\alpha$ 求和，得到的就是比较像的一般秩，且等于 (3)。比较箭头的核与余核只有可忽略因子，每份可忽略因子都是全底移位秩一局部系统。秩已相等，故全为零。

更精确地，若 $\alpha$ 处第 $i$ 份指数按重数记为 $e_{i,k}$，则核与余核具有同一一般秩
$$
     \sum_\alpha\ \sum_{k_1,\ldots,k_l}
       \min\left\{
         \sum_i ( e_{i,k_i})_+,\quad
         \sum_i (-e_{i,k_i})_+
           \right\}.
\tag{5}
$$
这里 $l$ 仅在本式表示列表长。因为逐项丢失的正部恰为两种费用中较小的一个。故有序比较为同构的充要条件正是 (4) 中没有来自**两个不同位置**的冲突，同一份内部有重合而只用它一份则不受影响。

## 三　回到单侧

185 的单侧每个位置都满足 (4)，因为 $T_0=-I$，$T_\infty$ 只含 $\mathrm i,-\mathrm i$。已得 (1)。最高交替的比较像由 185 同一论证是欧拉数一的单对象。式 (2) 在 $n=r=N$ 时给一般秩 $R$，唯一内部跳点在归一化后的 $1$，跳数一。用 185 的单指数公式，在 $\alpha=-1$ 上为 $-R$，在 $\pm\mathrm i$ 上为原始单槽 $T_\infty$ 的相应广义重数。即得所述端点 Jordan 块。
