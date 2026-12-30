# 93　任意有限对数的行混合，角度条件期望给出精确费用余项

[第 92 份](./92-sign-transfer.md)的三输入公式有一份不要求树形分解的推广。即使所有行对在同一矩阵里任意混合，仍得到同一个尖锐常数 $3/2$。其来源是行列式四次加权前后两种二矩 $3/2$ 和 $2/3$。这里给出可独立检查的代数定理，明确保留等号条件。

## 一　输入与结论

任取整数 $k\ge 1$。一次字母按 $2k$ 行排，每行四个字母。两行合为一对。用[第 90 份](../SpinGain/90-exact-five.md)的归一表 $W=W^o,\ V_i=X_i^o$。两个行矩阵是
$$
    S_1=\operatorname{diag}(1,-1),\qquad
    S_2=\begin{pmatrix}0&1\\1&0\end{pmatrix}.
$$
令实矩阵 g 同时满足
$$
              g(I_k\otimes S_a)g^t=I_k\otimes S_a,\qquad a=1,2 .
$$
这等价于 $g$ 为一个复正交矩阵的实化。确实将两式相除得 g 与由 $S_1S_2$ 定义的复结构交换，任一式连同复结构即给复对称型的保持。记对应复矩阵为 $G$。每个实 $2\times2$ 块都是复乘 $G_{ij}$。特别不要求 g 在欧氏内积下正交。

将原来的 k 对行称左侧，行代换以后的 k 对称为右侧。表的每个槽只使用自己的一对行。所有槽共享一个形式曲面系数环，点类 p 与八枚二次类 $\Xi_i$ 满足
$$
                 p^2=p\Xi_i=0,\qquad
                 \Xi_i\Xi_j=2\epsilon_i\delta_{ij}p .
$$
在每个槽取一对实数 $\mu_j,\tau_j$。左侧表取
$$
                 F_j=(1-\tau_jp)W-
                  \sqrt2\,\mu_j\sum_i\frac{\epsilon_i}2\Xi_i V_i .
$$
右侧取整体对偶 $F_j^\vee$，即只把末两列 $V_7,V_8$ 的号改变。固定一枚左槽 r 作为输出，删去它的输入，在余下 $2k-1$ 份上取积，再沿除 r 外的所有原始行取顶次。

**定理。** 结果恰是某个 $F(\mu,\tau)^\vee$ 的严格正倍数。存在一个只依赖静态行矩阵的概率空间，含实函数 $S_j$ 以及一枚函数 $P_r$。写 $L=\sum_{j\ne r}\mu_j S_j$，则
$$
 \boxed{\begin{aligned}
 \mu&=\mathbb E[P_rL],\qquad \mathbb E[P_r^2]=2/3,\\
 \tau-\tfrac32\mu^2
 &=\sum_{j\ne r}(\tau_j-\tfrac32\mu_j^2)
              +\mathbb E\left[(L-\tfrac32\mu P_r)^2\right].
 \end{aligned}}                                                       \tag{1}
$$
如果所有 $\tau_j\ge3\mu_j^2/2$，则 $\tau\ge3\mu^2/2$。所有中间步骤都严格按本定理的组合若干次即可逐层相加。若另作几何上的稳定分量抽取或曲面核变化，必须另计它们对点费用的影响。

当 $\mu\ne0$ 时，(1) 末项为零当且仅当 g 中有一个右槽恰取原左槽 r 的正或负恒等，其余所有槽的振幅均为零。更精确的定量估计见第 5 节。该结论不要求各个输入振幅同号。

## 二　为什么输出始终只有两个数

沿用[第 90 份](../SpinGain/90-exact-five.md)第 2 节的 $K_{ai}$。每个都是外乘二式与其内乘伴随的带号和。将它沿左边全部 k 对相加，得 $\mathcal K_{ai}$。因 g 同时保持 $I_k\otimes S_a$ 和逆矩阵形式，代换到右边仍得到同一算子。局部的标记方程为
$$
 K_{ai}W=0,\qquad
 K_{ai}V_j=2\epsilon_i\delta_{ij}V_{6+a}+2\delta_{6+a,j}V_i.
$$
右槽的带号标记 $\widehat V_j$ 则满足同式右边整体乘负一。两式由[第 90 份](../SpinGain/90-exact-five.md) 108 个有限恒等式给出。

在沿全体字母取顶次的配对下，二式外乘与二式收缩各自对称。后者可把两个内乘依次移到另一边，外微分符号与交换两次内乘的号相消。故在左减右的作用下整个积分不变。若填回 r 和全部 W，改动其中任意两槽为各自的带号标记，配对矩阵 $H_{ij}$ 满足
$$
                   H_{ij}=c\,\epsilon_i\delta_{ij}.
$$
这里每个左槽用 $V_i$，每个右槽用 $\widehat V_i$。理由是左减右恰使选中的两处都按同一标准生成元变化。六个前轴与两末轴之间的全部生成元以及它们的括号生成八维正交李代数。其标准表示没有固定向量，唯一不变双线性形式至多差标量为交型，也可直接从这些两坐标生成元求得。因此只换一槽时积分为零。

现在不填回 r。把其余左槽上的 $\mathcal K_{ai}$ 通过顶次配对移到右侧，分出 r 上的 $K_{ai}$。不带标记的输出以及两枚标记按交型缩并的输出都被 $K_{ai}$ 杀掉。带一枚标记时得到按右槽标准符号变化的八列。这里省下的一枚原始槽与所有别的槽共用同一复正交代换，不需把 g 人为切成小块。

上述两种局部方程可以完全定出形式。在一对的八个字母上，偶外代数维数 $128$。
* 全部 $K_{ai} f=0$ 的联立秩为 $127$，核恰由 W 张成。
* 对八个协变列的第一列 f，有 $K_{ai}f=0$（$i\ne1$）及 $K_{a1}^2 f=4f$。这些必要方程的联立秩也是 $127$，因而 $f$ 只能为 $V_1$ 的倍数。其余七列由生成元决定。

这两次消元在 [slot-covariance.py](./slot-covariance.py) 对有理数逐项核对，规模与 k 无关。半侧积分只出现偶字，因总体次数偶、积分删去 $8(k-1)$ 个一次字母。由此输出恰有定理中的形式，前置标量的正性稍后证明。

## 三　从行列式四次得到概率测度

对一对行 $(x,y)$，记 $\operatorname{vol}(z)$ 为四字母体积类，$u_\theta=x\cos\theta+y\sin\theta$。角平均用均匀概率测度。精确地，
$$
 \begin{aligned}
 W&=1-4\mathbb E_\theta\operatorname{vol}(u_\theta)
                     +\operatorname{vol}(x)\operatorname{vol}(y),\\
 V_7&=\operatorname{vol}(x)-\operatorname{vol}(y)
          =4\mathbb E_\theta\cos(2\theta)\operatorname{vol}(u_\theta).
 \end{aligned}                                                       \tag{2}
$$
用 $\mathbb E\cos^4\theta=3/8$、
$\mathbb E\cos^2\theta\sin^2\theta=1/8$ 和
$\mathbb E[\cos(2\theta)\cos^4\theta]=1/4$ 可直接展开。

先把 r 也填回 W。每个槽任选零、一、两行，记所选数为 $d_j$。一行时取 $u_{\theta_j}$，两行时取 $x,y$。只用 $\sum d_j=2k$ 的组合。按槽排序将所选行组成 $2k\times2k$ 实矩阵 B。对每个组合和各个一行角，给权
$$
                          4^{\#\{j:d_j=1\}}\,\det(B)^4 .              \tag{3}
$$
离散变量用计数测度，角变量用均匀概率。总质量写 $\mathcal Z$。因为一行槽个数为偶数，(2) 的负号相乘为正。外积体积是行列式的四次幂，故 $\mathcal Z$ 恰为全体 W 的顶次配对。至少有只选左侧全体的单位贡献，因而严格正。单对 W 的自配对为八，故第 1 节未填回 r 的输出秩因子为 $\mathcal Z/8$。

归一 (3) 为概率。给左槽 $\delta_j=1$，右槽 $\delta_j=-1$。定义
$$
                   S_j=-2\delta_j\,{\bf1}_{d_j=1}\cos(2\theta_j).
$$
由 (2)，将一槽换成其第七列等效于在积分中插入 $S_j/2$。由第 2 节任意两个不同槽的配对矩阵可知
$$
     \frac{\int\sum_i\epsilon_i V_{i,j}^{\rm signed}
                   V_{i,l}^{\rm signed}\prod_{h\ne j,l} W_h}{\mathcal Z}
                =-2\,\mathbb E[S_j S_l].
$$
具体地，第七列配对等于 $\mathbb E[S_j S_l]/4$，且 $\epsilon_7=-1$，故缩并八列给负八倍。这里 $\int$ 表示全取顶次。若其中一个槽为 r，则一对上
$\int V_7\widehat V_7=2$，$\int W^2=8$。所以
$$
            \mu=\sum_{j\ne r}\mu_j\,\mathbb E[S_r S_j],\qquad
            \tau=\sum_{j\ne r}\tau_j+
                  2\sum_{j<l,\ j,l\ne r}\mu_j\mu_l\,\mathbb E[S_j S_l].
                                                                        \tag{4}
$$
这一步把同一个非负行列式权同时用于所有相遇项，不能让每个输入槽各自选择一份概率。

## 四　两个二矩

任意左槽的其它槽积分结果是其 W 的固定倍数。右槽也如此，换到右边行作原始坐标即可，因 $|\det g|=1$。所以在 (3) 归一后，
$$
   \Pr(d_j=0)=\Pr(d_j=2)=1/8,\qquad
   \Pr(d_j=1)=3/4 .
$$
条件于 $d_j=1$ 时 $\theta_j$ 均匀，因为 W 在该对同时正交转动下不变，也可由
$\int W\operatorname{vol}(u_\theta)=-3/2$ 直接核对。因此
$$
                    \mathbb E S_j=0,\qquad\mathbb E S_j^2=3/2 .
$$

现在看给定其它所有槽时的条件均值 $P_j$。剩余 d 由行数决定。若不是一行则 $P_j=0$。一行时行列式仅按最后一行线性变化，除零质量配置外必有
$$
        \det B=r_0\cos(\theta_j-\phi_j),\qquad r_0>0 .
$$
故条件角密度为 $(8/3)\cos^4(\theta_j-\phi_j)$，相对于均匀概率测度。由二倍及四倍角的余弦积分，
$$
   P_j=-\tfrac43\delta_j\cos(2\phi_j),\qquad
   \mathbb E[\cos(4\theta_j)\mid\text{其余槽}]=\tfrac16\cos(4\phi_j).
$$
左侧四倍角余弦在全部一行事件上的平均是零，故同一事件下 $\mathbb E\cos(4\phi_j)=0$。于是
$$
                  \mathbb E P_j^2=\tfrac34\cdot\tfrac{16}9
                                             \cdot\tfrac12=\tfrac23 .
$$
这两个二矩恰好互为倒数。由 (4) 得 $\mu=\mathbb E[P_r L]$，
$\tau=\sum_{j\ne r}(\tau_j-3\mu_j^2/2)+\mathbb E L^2$。将 L 投到 $P_r$ 张成的一维空间即得 (1)。

## 五　等号与严格余项

写 $\Delta$ 为 (1) 最后一项。对 $j\ne r$，只在 $d_r\ne1,d_j=1$ 上估计。这里 $P_r=0$，给定除 j 外所有槽时，$L$ 只有 $\mu_j S_j$ 变化。该事件由其余槽决定，而
$$
   \operatorname{Var}(S_j\mid\text{其余槽})=
     \tfrac53-\tfrac{10}9\cos^2(2\phi_j)\ge\tfrac59
                     \qquad(d_j=1).
$$
故
$$
                 \Delta\ \ge\ \tfrac59\mu_j^2
                                \Pr(d_r\ne1,d_j=1).                  \tag{5}
$$
若 j 为另一个左槽，取左侧全部行只少 j 中一行，再取右槽 i 的一行。此时 $d_r=2$。行列式绝对值恰为 $|G_{ij}|$ 乘两枚单位行向量夹角正弦的绝对值（固定相位不影响角平均）。贡献质量是 $16\cdot(3/8)|G_{ij}|^4$。故
$$
                    \Delta\ge\frac{10\mu_j^2}{3\mathcal Z}
                                              \sum_i |G_{ij}|^4 .
$$
右槽 j 则取左侧全体只少位置 $l\ne r$ 中的一行，另取该右槽的一行，得
$$
                    \Delta\ge\frac{10\mu_j^2}{3\mathcal Z}
                                      \sum_{l\ne r}|G_{jl}|^4 .     \tag{6}
$$
因此余项为零时任何另一个左槽的振幅必为零。非零的右槽 j 只能在 r 处有系数，复正交性给 $G_{jr}=\pm1$ 且其余右槽在 r 上系数为零。若其余振幅全零，实际输出就是原槽原样转交，余项为零。输出振幅不为零时必须有且仅有这样的一枚输入，定理得证。[第 92 份](./92-sign-transfer.md)的微小转角在 (6) 下有四阶严格下界，和那里直接展开得到的主项同阶。

本定理只采用全标量积分和一对保留输出。多对同时保留，额外支撑层修正，或者保留不同的高阶曲面信息，都可能改变最后的可达范围。
