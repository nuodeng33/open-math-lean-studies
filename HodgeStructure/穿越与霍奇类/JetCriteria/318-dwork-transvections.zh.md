# 318　素数次 Dwork 族的各角色，直接由全部节点与环面看不可约性

**工作手证。** 取奇素数 $\ell\ge5$，$n=\ell-2$，令
$$
 X_t=\{Q_t=0\}\subset\mathbb P^{\ell-1},\qquad
 Q_t=\tfrac1\ell\sum_{i=1}^\ell x_i^\ell-t\prod_{i=1}^\ell x_i,
          \qquad t\in B=\mathbb A^1\setminus\mu_\ell .
$$
本组从实际几何取出有全正交霍奇群的五维体积实例，还要在 $\ell=5$ 时同时实现整张很一般三维簇所有幂的有理霍奇类。Dwork 族与超几何系统的联系已有大量研究，参看 [Katz，Another look at the Dwork family](https://web.math.princeton.edu/~nmk/dworkfam64.pdf)。以下直接做复数域上的单值计算。

令
$$
        G=\{(\zeta_i)\in\mu_\ell^\ell:\prod\zeta_i=1\}/\mu_\ell
$$
作用于各纤维，末项表示对角。用 $v\in\mathbb F_\ell^\ell$、$\sum_i v_i=0$ 模共同平移来标字符，$M_v\subset H^n(X_t,\mathbb C)$ 为相应特征空间。按正向拉回约定作标记。令
$$
        L(v)=\{a\in\mathbb F_\ell:v_i+a\ne0\text{ 对全部 }i\}.
$$
则
$$
                         \dim M_v=|L(v)|.
$$

确实只须在费马纤维 $t=0$ 计数。因为 $n$ 奇，中次全部本原。由 [Griffiths 留数公式](https://wrap.warwick.ac.uk/id/eprint/98276/1/WRAP_Theses_Fatighenti_2017.pdf#page=24)，对每一枚平移后全部坐标在 $1,\ldots,\ell-1$ 的字 $w$，单项式 $x^{w-1}$ 在雅可比环内给一枚非零基元，标准顶式贡献全部位置各一次。取 $b+1=\sum_i w_i/\ell$ 时其型为 $(n-b,b)$。这枚完整对角字符出现一次，限制到 $G$ 即知公式。特别没有任何完整字符含零坐标。以后仅谈 $M_v\ne0$ 的情形。

## 一　没有非零固定向量

在全部有限参数 $t$ 上取总空间 $\mathcal X$。它光滑。全部坐标非零时对参数的导数不为零；有坐标为零时任一非零坐标相应的偏导不为零。取保留 $\mathcal X$ 的光滑射影紧化。任一单值固定的中次类由全局不变圈定理来自该紧化。

总空间中所有坐标非零的部分就是 $(\mathbb C^\times)^{\ell-1}$，因为 $t$ 由坐标唯一确定。其 $H^n$ 纯权 $2n$，所以来自光滑射影紧化的 $n$ 次类在此为零。因此固定类在光滑纤维上支撑于坐标除子并。各份坐标除子都是光滑费马超曲面 $D_i$，维数 $n-1$。由带支撑对偶和最低权同调从所有分量解消满推的性质（见 [292](./292-many-incidence.zh.md) 第二节），所给类是
$$
                 \bigoplus_i H^{n-2}(D_i)(-1)
                            \longrightarrow H^n(X_t)
$$
的像。左边全为零，因为 $n-2$ 为低于中次的奇数。证明完毕。

## 二　每个坏值在每个字符上至多留一个秩一算子

有限坏值恰为 $t^\ell=1$。在 $x_\ell=1$ 的仿射图中解偏导和方程，所有坐标非零且 $x_i^\ell=1$，$\prod x_i=t^{-1}$。节点由 $G$ 自由传递。对数坐标下 Hessian 为 $\ell I-\mathbf1\mathbf1^t$，矩阵大小 $\ell-1$，可逆。参数导数非零，故是普通二重点的横截光滑化。

以零为基点，用径向路径和各坏值的小圈给单值 $T_j$，$j\in\mathbb Z/\ell$。它们生成整个单值群。在 $M_v$ 上令 $N_j=T_j-1$，则
$$
                             N_j^2=0,\qquad\operatorname{rank}N_j\le1 .
$$
具体地，在某个坏值的各节点取两两不交、按 $G$ 移动的小球。去掉球内部的部分在整小盘上局部平凡，含边界亦然。故 $T_j-1$ 的像来自各局部 Milnor 纤维相对边界的中次直和。每点是一维，局部单值为球面上对径，因 $n$ 奇而在此为恒等。这也可由[Picard–Lefschetz 公式](https://public.websites.umich.edu/~dajost/Cubics/Sections/5%20Monodromy%20and%20Lefschetz.pdf#page=5)逐点看出。各节点自由传递，直和为正则表示，每字符只占一次。给出两式。

## 三　素数使每个非零箭头足以绕遍全部节点

乘第一坐标以原始 $\ell$ 次单位根并反向旋转参数，给出保持全部字符的族对称性。故各 $N_j$ 被循环共轭。第一节排除全零，遂可写作
$$
                 N_j=u_j\otimes\lambda_j,\quad
                 u_j\ne0,\quad\lambda_j\ne0,\quad\lambda_j(u_j)=0 .
$$
全部 $\lambda_j$ 张满对偶，否则有共同固定向量。全部 $u_j$ 也张满，因为对偶变分没有固定向量，由交型同 $-v$ 字符的完美配对即可。

若 $\lambda_l(u_j)\ne0$，从 $j$ 画有向边到 $l$。存在至少一条边；由循环共轭，所有同一差的边都存在。这个差非零，模素数生成全群。故有向图强连通。任何非零单值子空间先含某个 $u_j$，沿边即含所有 $u_l$。这证明各 $M_v$ 不可约。

还得到全部字符的联合代数单值群连通。各生成元在整个中次上的偏差平方为零，其整数幂闭包就是经过单位的一参数幺幂群。每个生成元均属于代数单值群的单位分支，故结论成立。
