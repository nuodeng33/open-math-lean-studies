# 不同域的标架如何共同检验全部有理张量

设 $d>0$ 是有理数，$A=e_1,B=e_2$ 为两个有理正单位轴，另外六个负方向配成
$$
 (C_0,D_0)=(e_0,e_3),\qquad
 (C_1,D_1)=(e_4,e_5),\qquad
 (C_2,D_2)=(e_6,e_7).
$$
负方向的平方为 $C_i^2=-r_i$、$D_i^2=-1$，其中 $r=(d,1,1)$。以下用同一字母表示轴和对应的 Clifford 矩阵。下标不是坐标域的编号。

## 下界

把指定实子域放在有理代数 $\mathcal A=\prod_j K_j$ 中。一组标架的两列给出一个有理线性映射
$$
 \mathbb Q^8\longrightarrow \mathcal A^2,\qquad
 v\longmapsto (((v,x_j))_j,((v,y_j))_j).
$$
目标维数不到八时必有非零核向量 $v$。于是 $E(v)$ 与所有选中标架的两轴积交换。轴的迹配对和此前的全周期检验表明，它不能与整族正标架的两轴积都交换。对应二阶张量 $E(v)\chi$ 也给出遗漏。见 [obstruction](KSFinalExactBudget.lean) 和 [all_complete](KSFinalDomain.lean)。

## 真实标架

若 $\dim_{\mathbb Q}\mathcal A\ge4$，选有理线性无关的
$1,\lambda_0,\lambda_1,\lambda_2$。记
$$
 S=\sum_i r_i\lambda_i^2,\qquad T=\sum_i\lambda_i^2.
$$
对非零小有理数 $h$，使用
$$
 x=\frac{(1+h^2S)A+2h\sum_i\lambda_i C_i}{1-h^2S},
 \qquad
 y=\frac{(1+h^4T)B+2h^2\sum_i\lambda_i D_i}{1-h^4T}.
$$
每个分量都留在指定域中。由支集不交，两个分子正交，长度平方分别为分母的平方。分量个数有限，所有分母在零附近同时非零。见 [分子及内积](KSFinalDomain.lean) 和 [归一化](KSFinalNormalize.lean)。

## 证明中允许怎样读取系数

$M(h)$ 表示两个分子的 Clifford 乘积。给定任意有理张量 $t$，若每个标架的作用都杀死它，逐分量乘掉两个分母后，$M(h)$ 在 $\mathcal A$ 中的逐槽作用也杀死它。此时任何有理线性泛函 $f:\mathcal A\to\mathbb Q$ 都可以用于这个零等式，得到 $f(M(h))$ 的作用杀死 $t$。这里只对同一个有理张量使用线性方程的后果，不给样本添加任意坐标查询。见 [joint_scalar 和 recover_reading](KSFinalMixing.lean)。

令 $f_*$ 读取常数，$f_i$ 读取第 $i$ 个选定系数。泛函在这四个数张成空间以外的值可以任意。写
$$
 P=AB,\qquad X_i=C_iB,\qquad Y_i=AD_i.
$$
[逐项展开](KSFinalReconstruction.lean)给出连续矩阵多项式 $G,H_i$，使得
$$
 f_*(M)=P+h^2G(h),\qquad
 \frac{f_i(M)-h^2 f_i(S)f_*(M)}{2h}
    = X_i+hY_i+h^2H_i(h).
$$
减掉第二式中的常数方向污染很重要。没有要求 $S,T$ 有理，也不要求三个非单位系数彼此相乘仍落回四维张成。

## 同时恢复低阶和高阶方向

记 $\mathcal R(h)$ 为所有 $f(M(h))$ 张成的最小括号封闭有理线性空间。若一个连续矩阵函数在每个非零 $h$ 均落入 $\mathcal R(h)$，把它在零处的值计入 $\mathcal L$。这个极限空间对括号和有理线性组合封闭。恒等式
$$
 [X_i,Y_j]=0,\qquad
 [X_j,[X_i,X_j]]=-4r_j X_i \quad(i\ne j)
$$
给出恢复方法。记前节的第二个表达式为 $N_i(h)$，则
$$
 [N_j(h),[N_i(h),N_j(h)]]
      =-4r_j X_i+h^2 Q_{ij}(h)
$$
且余项连续。它与 $N_i(h)$ 的常数方向相同，一次项为零。抵消常数、除以 $h$，得到 $Y_i\in\mathcal L$。因此 $P,X_i,Y_i$ 全部在 $\mathcal L$ 内。取括号得到以 $B$ 为共同端点的七个旋转，再取两两括号得到全部二十八个旋转。见 [两层恢复](KSFinalTwoLayers.lean)。

这还需要一次从零到非零的论证。选出旋转空间的一组基，为每个基向量选一条上述连续函数，将坐标泛函延长至全矩阵空间。得到的方阵在零点为恒等，因而在同一邻域内行列式保持非零。[eventual_span](KSFinalOpenSpan.lean) 由此证明，对每个足够小的非零 $h$，$\mathcal R(h)$ 已经等于整个旋转空间。这个邻域在固定任何张量之前就已经选好。

最后，张量稳定子对括号封闭。于是同时通过有限标架检验的任意有理张量必被全部旋转杀死。[every_tensor](KSFinalMixing.lean) 给出的量词顺序是先选一组标架，再检验任意次数和任意数组。

## 少一个域次数时仍能做什么

总次数达到三时，取最后一对的系数为零，只使用两对负轴。上面的括号只需另一个不同的下标，因此仍能得到前六个轴的全部十五个方向。[six_exists](KSFinalSixTests.lean) 给出实际标架。由 [六轴证书](THREE.md) 可排除共同除子乘积，并保持同一个固定投影的 $1/2$ 门槛。此时没有声称全部张量都已被检测。恰好总次数三时，前面的核向量一定存在。
