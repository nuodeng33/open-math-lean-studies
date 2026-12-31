# 一张四面体关联表在 Shioda–Inose 曲面上给出 23040 倍整行列式

本份取任一具有 Shioda–Inose 结构的复射影 K3 曲面 $S$。记其完整二次整格为 $\Lambda$。对任意原始极化 $h$，记
$$
        \operatorname{vol}_{h^\perp}
           =\sum_{\sigma\in\mathfrak S_{21}}\operatorname{sgn}(\sigma)
             v_{\sigma(1)}\otimes\cdots\otimes v_{\sigma(21)}
$$
其中 $v_i$ 是 $h^\perp\cap\Lambda$ 的整基。只差定向符号。以下直接给出
$$
                  \boxed{23040\,\operatorname{vol}_{h^\perp}}
$$
在 $S^{21}$ 上的整代数实现，允许整数系数、有正有负。重点是这个倍数统一，不依赖极化度、超越格判别式或[第 118 份](./118-integral-slices.md)中旋转的分母。没有断言倍数最小，也不把这一范围说成一般二次极化 K3。

## 一　把一个完整的六维整格搬过来

由 [Morrison 备注 6.2、定理 6.3](https://web.math.ucsb.edu/~drm/papers/k3Picard.pdf#page=14)，有两张度二有理映射
$$
                   S\xrightarrow{\ \pi\ }Y
                      \xleftarrow{\ r\ } A,\qquad Y=\operatorname{Km}(A)
$$
其中 $A$ 是阿贝尔曲面。箭头用图闭包作对应。$\pi_*:T_S(2)\to T_Y$ 和 $r_*:T_A(2)\to T_Y$ 在超越整格上为等距。故
$$
            \psi=(\pi_*|_{T_S})^{-1} r_*|_{T_A}:T_A\to T_S
$$
是整霍奇等距，而整代数对应 $P=\pi^* r_*$ 在 $T_A$ 上等于 $2\psi$。这里 $\pi^*$ 是转置，在超越部分与 $\pi_*$ 互为二倍逆。

将 $T_A$ 原始嵌入 $H^2(A,\mathbb Z)\perp E_8(-1)^2$，或经 $\psi$ 原始嵌入 $\Lambda$。因秩至多五，依 [Morrison 定义 1.8、推论 2.10 及 6.3 的证明](https://web.math.ucsb.edu/~drm/papers/k3Picard.pdf#page=5)，这两个嵌入可用在给定定义域上保持恒等的整等距认同。故有整格分解
$$
             \Lambda=\Phi(H^2(A,\mathbb Z))\perp E_8(-1)^2,
             \qquad \Phi|_{T_A}=\psi .
$$
$\Phi$ 为霍奇箭头，因为超越部分已经如此，其余正交方向都是 $(1,1)$ 型。两份 $E_8(-1)$ 都由除子实现。

差 $2\Phi-P$ 在二次群上为整霍奇映射，杀掉 $T_A$，且像落在 $\operatorname{NS}(S)$ 内。这是因为两者在超越部分相同，在除子部分都落在除子空间中，整的 $(1,1)$ 类即除子类。$H^2(A,\mathbb Z)$ 幺模，$\operatorname{NS}(A)$ 原始，故
$$
       H^2(A,\mathbb Z)/T_A\simeq\operatorname{NS}(A)^\vee .
$$
于是差来自 $\operatorname{NS}(A)\otimes\operatorname{NS}(S)$ 的**整张量**，可用除子外积补上。由此 $2\Phi$ 在二次群上是整代数对应的作用，无需除以任何随格变化的判别式。末端与 $S$ 上对角减去两项单位和点的外积所得的整二次投影复合，记新对应为 $G$。它只传递二次位置。

## 二　阿贝尔曲面六槽上只用一次核

取四面体定向边关联矩阵删去一行
$$
 C=\left(\begin{array}{rrrrrr}
  1&0&0&1&1&0\\
  0&1&0&-1&0&1\\
  0&0&1&0&-1&-1
 \end{array}\right).
$$
用它定义 $A^6\to A^3$。前三列是单位阵，所以原点的逆像 $Z$ 就是一张光滑 $A^3$，其整类为原点类的拉回。对有序张量求带号和均不除以阶乘。断言 $Z$ 的六个二次位置一起作带号和得到 $-360$ 倍 $H^2(A,\mathbb Z)$ 的整基体积，符号按以下约定。

在 $H^1(A,\mathbb Z)$ 取定向整基，编号 $0,1,2,3$，则二次整基为六个递增二元组，字典序记为 $P_1,\ldots,P_6$。对置换 $\sigma$，六槽中相应二次基张量的系数为
$$
             (-1)^{\operatorname{inv}(P_{\sigma(1)}\cdots P_{\sigma(6)})}
              \prod_{i=0}^3 \det C_{\,j:\ i\in P_{\sigma(j)}} .
$$
其中逆序数在十二个数的拼接串上取，同值不计，选出的三列按原顺序。确实，三份顶外积先按一次基标号分组，符号为 $(-1)^{\binom32\binom42}=1$。各组的三枚拉回一次类外积给相应子式。排回六个槽的顺序正给上式。

再乘 $\operatorname{sgn}(\sigma)$ 后，[整数枚举](./tetrahedron.py)在 $720$ 份中得到 $360$ 份为 $-1$、其余为零。这里仅计算四枚三阶子式和两次逆序号，没有浮点步骤。所有带重复二元组的项都被外部带号和消去。故系数为 $-360$。

## 三　合成时只作一次二十二槽交替

先取 $(G^{\boxtimes6})_* Z$，再外乘所补 $E_8(-1)^2$ 的十六枚整基除子。直接对二十二个位置作一次未除阶乘的交替。第二节的系数和已经是此次交替收集六槽所需的总系数，不再预先另作六槽交替。故所得整循环的类为
$$
                  \pm 2^6\cdot360\,\operatorname{vol}_\Lambda .
$$
用 $h$ 交第一槽并推出。由于 $\Lambda$ 幺模且 $h$ 原始，泛函 $(h,-)$ 的整像为 $\mathbb Z$。用一枚与 $h$ 配对为一的整向量补齐 $h^\perp$ 的整基，立即看到收缩正给 $\pm\operatorname{vol}_{h^\perp}$，没有额外的 $(h,h)$ 或阶乘。得到所述倍数。

这是手证加有限符号计算。它并未把所有积分霍奇类约化到这枚行列式，也没有从一个固定有限倍推出最小倍数为一。
