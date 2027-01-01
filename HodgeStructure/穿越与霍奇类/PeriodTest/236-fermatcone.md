# 236　固定一对位置的整霍奇类全部由锥给出

**工作手证，待独立复核。** 记 $F=F_6(d)$，$S=F_4(d)$，$d\ge2$。对任一对位置 $e$ 令 $T_e$ 为将这两个坐标同时乘同一本原 $d$ 次单位根的拉回。以下整数陈述不需要全体平面生成格的饱和性，也不需要猜想所有 $H^4(F)$ 中的整霍奇类已代数。

$$
 \boxed{\quad
     \alpha\in H^4(F,\mathbb Z)\cap H^{2,2},\quad T_e\alpha=\alpha
        \quad\Longrightarrow\quad \alpha\in\Lambda .
       \quad}                                                       \tag{1}
$$
因此对任意整霍奇输入 $x$，令 $P_e=d^{-1}\sum_{j=0}^{d-1}T_e^j$，就有 $dP_e x\in\Lambda$。若再对任意另一对 $f$ 投影，亦有 $d^2 P_fP_e x\in\Lambda$，因为坐标旋转保持整代数循环。不是要求同时换坐标的每枚类都具有单个指定角色。

$d=2$ 时 $F$ 是光滑四维二次超曲面，中次整格由两族平面生成，(1) 直接成立。以下按 $d\ge3$ 使用 Pham 的同调计算。

## 一　锥补集的四次整群无挠

不妨 $e=\{5,6\}$，取
$$
     Z=\{x_5^d+x_6^d=0\}\ \subset F,\qquad U=F\setminus Z .
$$
按 $[x_5:x_6]$ 有纤维丛 $U\to B=\mathbf P^1\setminus F_2(d)$。局部将这两个坐标固定为一组比例代表，取 $-(x_5^d+x_6^d)$ 的 $d$ 次根缩放其余坐标，纤维即仿射三维费马簇
$$
                       A=\{z_1^d+\cdots+z_4^d=1\}.
$$
每枚缺点的正向小圈在纤维诱导同一个对角缩放或其逆，记其在 $M=H^3(A,\mathbb Z)$ 上的作用为 $T$。按 [Looijenga 所述 Milnor 纤维与 Pham 命题 2.1](https://webspace.science.uu.nl/~looij101/fermatperiod2standard.pdf#page=4)，$A$ 同伦等价于三维球面的一点并，且对循环群 $G=\langle t\rangle$，$|G|=d$，有
$$
                       M\simeq I^{\otimes 4},\qquad
           I=\ker [\mathbb Z G\longrightarrow\mathbb Z],
$$
$G$ 在四份上同时作用。原始同调表述中的单因子为 $\mathbb Z G/(\sum t^i)$，其整对偶就是 $I$，也可以用 $1-t$ 直接识别；全部改成逆作用亦同构。

令 $N=1+T+\cdots+T^{d-1}$。有
$$
                        \ker N/(T-1)M=0 .
$$
确实对任意整自由 $G$ 模 $L$，将
$0\to I\otimes L\to\mathbb Z G\otimes L\to L\to0$
代入 $N,T-1$ 交替的双向周期复形。中项按 $g\otimes l\mapsto g\otimes g^{-1}l$ 化成只在第一因子平移，故两处均正合。于是每张一次 $I$ 将两格同调互换。张四次后回到平凡模 $\mathbb Z$ 的同一格，$N$ 为乘 $d$，核零。因此 $M/(T-1)M$ 经 $N$ 单射到 $M$，整无挠。

底 $B$ 收缩到 $d-1$ 个圆的一点并，由任意 $d-1$ 个缺点的小圈取自由生成元。纤维丛谱序列给
$$
        H^4(U,\mathbb Z)\simeq H^1(B,M)
        \simeq M^{d-1}/\{((T-1)m,\ldots,(T-1)m):m\in M\} .
$$
除第一坐标外各坐标减去第一坐标，即分为 $M/(T-1)M$ 及 $d-2$ 份 $M$，所以无挠。

## 二　从有理支撑到整支撑

$Z$ 是 $d$ 份以 $S$ 为底的射影锥 $Z_i$ 的并，顶点分别为 $F_2(d)$ 的各点。记
$$
                    J_i:H^2(S,\mathbb Z)\to H^4(F,\mathbb Z)
$$
为 W1404 的合并对应在第二因子取第 $i$ 个点类所得映射。其像支撑在 $Z_i$。由 W1404，$J$ 在
$$
         H^2_{\rm prim}(S)\otimes\widetilde H^0(F_2(d))
$$
上有理单射，像恰为所有满足第五、六位相反的本原角色之和；直接由 $J^tJ=-d$ 和各线上的同构即可见。环境 $h^2$ 也有有理锥支撑，例如取 $Z$ 与一般超平面的交再除以 $d$。因而固定子空间 $(H^4(F,\mathbb Q))^{T_e}$ 全部在 $U$ 上消失。由第一节，这一子空间中的整向量在 $U$ 的**整上同调**上消失。

按定位和对偶，这样的整向量来自 $H_4(Z,\mathbb Z)$。各锥两两交都是 $S$，且 $H_3(S,\mathbb Z)=0$ 由弱 Lefschetz 和对偶。对锥逐个作 Mayer–Vietoris 得到 $\bigoplus_i H_4(Z_i,\mathbb Z)\to H_4(Z,\mathbb Z)$ 满。单锥去掉顶点为 $S$ 上一条复线丛，Borel–Moore 同调的 Thom 同构给
$$
        H_4(Z_i,\mathbb Z)\simeq H_4^{BM}(Z_i\setminus\{\text{顶点}\},\mathbb Z)
                              \simeq H_2(S,\mathbb Z).
$$
后者经对偶正是 $J_i$ 的来源。核查映射时，可将锥解消为 $S$ 上射影直线丛，沿丛拉回再推下。在去顶点部分是相应线丛的 Thom 映射，顶点本身的四次、三次同调都为零。注意这里用的 Borel–Moore 同调允许局部有限链。

## 三　不把整极化投影假设成可用

对 (1) 中的 $\alpha$，上一节给整的 $\beta_i\in H^2(S,\mathbb Z)$ 使
$$
                         \alpha=\sum_i J_i\beta_i .
$$
取 $(2,0)$ 部分 $\beta_i^{2,0}$。它们全在本原部分。其和经 $J_i$ 送到的型为 $(3,1)$，故输出为零。另一方面，$J$ 杀掉 $H^2_{\rm prim}(S)\otimes\mathbb Q\,1$，因为第一因子各个本原角色非平凡，而后两位置此时平凡，目标中不存在这样的角色。对余下的约化零次部分用第二节的单射，得 $\beta_i^{2,0}=\beta_1^{2,0}$ 对所有 $i$ 成立。

故每枚 $\beta_i-\beta_1$ 都是整 $(1,1)$ 类，由除子定理实现。减掉这些已知整代数类经 $J_i$ 的像后，只余 $\sum_i J_i\beta_1$，一份在最后两槽上都平凡的整向量。它落在环境直线 $\mathbb Q h^2$ 上，而 $h^2$ 与任一配对线性平面的交数为一，故整向量必为 $h^2$ 的整数倍。这就证明了 (1)。

这里用到的只有**固定一对**的整饱和，不从所有配对平面的可能整体饱和倒推，也未把 $H^2(S)$ 在有理数上的原始分裂当作整格直和。
