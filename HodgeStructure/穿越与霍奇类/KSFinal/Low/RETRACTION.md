# 判定共同二式生成的一个可逆步骤

这是一条关于有理张量和线性操作的数学推导。它的正反两个方向对每个实际标架族分别成立，允许该族拥有额外的共同端同态。

## 1. 设置和结论

令 $W$ 为有限维有理向量空间，$\chi$ 为非退化交替矩阵，
$$
 \rho(X)=\chi^{-1}X^{\mathsf T}\chi.
$$
令 $H\subseteq\operatorname{End}_{\mathbb Q}W$ 为含单位且在 $\rho$ 下封闭的有理子代数，定义
$$
 D=\{\chi A:A\in H,\ \rho(A)=A\},\qquad
 B=\operatorname{span}_{\mathbb Q}\{P\wedge Q:P,Q\in D\}.
$$
令 $\mathcal F$ 为矩阵空间上由 $H$ 的左右乘、$\rho$ 及 $X\mapsto\operatorname{tr}(X)I$ 生成的有理算子代数。把其中的操作称为免费，只规定可用操作的种类，不限制复合次数。

令 $L$ 为已有的四式读出
$$
 L_\omega(X)=-\chi^{-1}
 \left(\sum_{k,l}\omega_{ijkl}
 \left(\frac{X+\rho(X)}2\,\chi^{-1}\right)_{kl}\right)_{ij}.
$$
则存在显式有理线性映射 $S$ 使得
$$
 S L_\omega=\omega,\qquad S(\mathcal F)=B,\qquad
 L_\omega\in\mathcal F\ \Longleftrightarrow\ \omega\in B.
$$
更精确地说，$L$ 诱导分裂单射
$$
 \Lambda^4W^*/B\ \longrightarrow\
 \operatorname{End}_{\mathbb Q}(\operatorname{End}_{\mathbb Q} W)/\mathcal F
$$
并且 $S$ 诱导其左逆。右侧仅取有理向量空间的商。$\mathcal F$ 不要求是双边理想。

## 2. 先证明一个方向

对 $P=\chi A\in D$ 写 $Y=(X+\rho(X))/2$，已有的缩并公式给出
$$
 L_{P\wedge P/2}(X)=\operatorname{tr}(AY)A-2AYA.
$$
它属于 $\mathcal F$。由极化，$L(B)\subseteq\mathcal F$。

## 3. 反向构造

给定矩阵单位 $E_{lk}$，把任意线性算子 $M$ 变成四槽数组
$$
 K_M(i,j,k,l)=\big[\chi M(E_{lk}\chi)\big]_{ij}.
$$
记 $\operatorname{Alt}$ 为四槽所有带符号置换之和除以 $24$，令 $S(M)=\operatorname{Alt}K_M$。特别地，
$$
 \rho(E_{lk}\chi)=-E_{kl}\chi,\qquad
 \frac{E_{lk}\chi+\rho(E_{lk}\chi)}{2}\chi^{-1}
  =\frac{E_{lk}-E_{kl}}{2}.
$$
直接代入得 $K_{L_\omega}=\omega$，从而 $S L_\omega=\omega$。

接着证明 $S(\mathcal F)\subseteq B$。所有免费操作都是下列三类的有理线性组合，$A,B'\in H$。
$$
 A X B',\qquad A \rho(X) B',\qquad \operatorname{tr}(AX)B'.
$$
这三个族的线性张成包含恒等。左复合左右乘算子时显然保持闭合。左复合 $\rho$ 时，利用反自同构及 $\rho(H)=H$。左复合迹乘恒等时，前两类通过迹的循环律和 $\operatorname{tr}(\rho(X))=\operatorname{tr}(X)$ 化为第三类，第三类仍保持在张成内。故取任意有限次复合不会逃出上述张成。

令 $P=\chi A,Q=\chi B'$。在三类算子上，$K_M$ 分别等于
$$
 P_{il}Q_{kj},\qquad -P_{ik}Q_{lj},\qquad Q_{ij}P_{kl}.
$$
完全交替后，每个二因子只保留其反对称部分。而
$$
 (P-P^{\mathsf T})/2=\chi(A+\rho(A))/2\in D,
$$
同样对 $Q$ 成立。因此 $S(M)\in B$。结合前面的两个包含和左逆恒等式，得到全部结论。

## 4. 在实际周期上取什么代数

以三十二维旋表为例，给定任意标架族 $F$，写各点在二式系数上的生成元为 $J_i$，满足 $J_i\chi+\chi J_i^{\mathsf T}=0$。取
$$
 H_F=\{A\in M_{32}(\mathbb Q):J_i A^{\mathsf T}=A^{\mathsf T}J_i\text{ 对每个 }i\}.
$$
等价地，$A$ 与每个 $J_i^{\mathsf T}$ 交换。由于 $\rho(J_i^{\mathsf T})=-J_i^{\mathsf T}$，此代数在伴随下封闭。$\chi$ 可逆，故共同满足 $J_i P+P J_i^{\mathsf T}=0$ 的有理交替二式恰为 $D$。这里不需要任何稠密性或一般位置。个别周期含额外 Hodge 方向时也仍成立。

特别地，设 $\Pi_9$ 为九轴迹投影，轴 $A_i$ 自伴，$A_i^2=\nu_i I$。由
$$
 \Pi_9(X)=\sum_{i=1}^9\frac{\operatorname{tr}(A_i X)}{32\nu_i} A_i
$$
得到
$$
 K_{\Pi_9}(a,b,c,e)=\frac1{32}
   \sum_i \nu_i^{-1}(\chi A_i)_{ab}(\chi A_i)_{ce},\qquad
 S(\Pi_9)=\frac1{96}\Omega .
$$
式中使用了归一化完全交替，即一对相同的交替二式完全交替后为该二式半平方的三分之一。已知的标记线投影属于每个 $\mathcal F$，因此 $\Pi_8$ 免费便推出 $\Omega\in B$。反过来，若 $\Omega\in B$，已有一次 $\Omega$ 收缩精确恢复公式的每步都免费。于是
$$
 \boxed{\Pi_8\in\mathcal F
   \ \Longleftrightarrow\ \Omega\in B
   \ \Longleftrightarrow\ L_\Omega\in\mathcal F.}
$$

## 5. 可迁移的结论和边界

对任意多个交替四式 $\omega_j$ 和任意有限有理系数 $a_j$，
$$
 \sum_j a_j L_{\omega_j}\in\mathcal F
 \quad\Longleftrightarrow\quad
 \sum_j a_j\omega_j\in B .
$$
因此在这个商中，所有有理线性关系和独立方向数均保持。解码用同一个 $S$，与 $H$ 的大小及样本选择无关。

这里没有主张允许在收费读出前后任意插入免费算子后，仍旧保持同样的最小查询次数。特别地，没有把阿贝尔簇的非除子型 Hodge 类称为非代数类。该结果回答的是指定张量能否由共同二式生成，以及这个问题如何无损地转入指定操作代数。


[分裂的形式化](KSFinalCrQuotient.lean)直接使用商空间、线性映射与左逆。一般情形不限制维数、生成元个数或共同代数的大小。[实际周期上的判据](KSFinalCrTarget.lean)允许所有共同端同态。关于加入免费前后处理的计算模型，另见[一层检验](ONE-LAYER.md)。
