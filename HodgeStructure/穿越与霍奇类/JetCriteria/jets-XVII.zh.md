# 厚化检验 XVII　奇数余维也有遍历全部整数次数的固定阿贝尔簇

本页给 W1267、1269–1271 的变体。保留一个与 CM 不同源的椭圆主因子，并用两枚 CM 因子补足极化相似。这样在每个中间余维 $p\ge2$ 都有一张固定的代数数定义阿贝尔簇和一份固定的**复数**读数 $\alpha$，对所有正整数 $d$ 都有
$$
        (3d)^{2p}\le b_{d,m}(\alpha)\le C_m d^{2p},
             \qquad m\ge\left\lceil\frac{2p}{p-1}\right\rceil .             \tag{1}
$$
偶数 $p$ 可直接用 W1270。这里构造奇数 $p$ 的新例。没有声称原来无复乘椭圆曲线的同一次幂能以同样的整相似变换实现每个 $d$，也没有构造有理霍奇反例。均为手证。

## 一　四维块外的两维如何填入

取奇数 $p\ge3$，$n=2p$，$r=n-2$ 是四的倍数。沿 W1267 取无复乘椭圆曲线 $E$，另取 $F:y^2=x^3-x$，故 $F$ 有 $\mathbb Z[\mathrm i]$ 作用。令
$$
           A=E^r\times F^2,\qquad
           L=\boxtimes_{j=1}^n\mathcal O(3[0]).
$$
写 $U=H^1(E,\mathbb Q)$，令 $T\subset H^2(F^2,\mathbb Q)$ 是 $(2,0)$ 和 $(0,2)$ 两条复线的有理形式。可直接取 $[\mathrm i]$ 同时作用在两份 $F$ 时的 $-1$ 特征空间。其余全部 $(1,1)$ 部分都是 $+1$ 特征空间。考虑
$$
               W=\operatorname{Sym}^{r} U\otimes T\subset H^n(A,\mathbb Q).
$$
每一槽都是一次，故 $W$ 本原。

这是有理不可约霍奇结构。的确，$U$ 上的霍奇群为 $\mathrm{SL}_2$，而 $H^1(F)$ 上的霍奇群交换，因为必须与 $\mathbb Q(\mathrm i)$ 交换。联合霍奇群在第一因子的投影满，换位子群因而含有 $\mathrm{SL}_2$ 只动第一因子。也可对李代数先取括号，看其射至 $\mathfrak{sl}_2$ 且另边为零。$\operatorname{Sym}^r U$ 绝对不可约，所以任意有理子霍奇结构作为 $\mathrm{SL}_2$ 子模只能是 $\operatorname{Sym}^r U\otimes T'$。由霍奇圆保持，$T'$ 是 $T$ 的有理子霍奇结构，而 $T$ 的两型互为共轭，没有非零真子结构。证毕。因为 $W$ 含 $(n,0)$，有 $W_\mathbb C\cap N^1H^n(A,\mathbb C)=0$。

在代数数上取 $\omega\in H^0(E,\Omega^1)$ 非零，$\eta\in H^1_{\rm dR}(E)$ 在 $H^1(\mathcal O_E)$ 的像非零，$\sigma\in H^0(F,\Omega^1)$ 非零。令
$$
       w=\operatorname{Sym}(\omega^{\otimes(p-2)}\otimes\eta^{\otimes p})
                          \otimes(\sigma\boxtimes\sigma),\qquad
       \alpha=\operatorname{gr}_F^p w .
$$
前部有 $2p-2$ 槽，尾部贡献两份全纯次数，故 $\alpha$ 是 $W_\mathbb C$ 的非零 $(p,p)$ 向量，不在 $N^1$ 中。$w$ 本身已在代数数上定义。故对 $|L|$ 的一张代数数定义光滑成员，W1263 的相对整类构造给出每个固定层数上的实际向量丛差，读数为 $\alpha$。

## 二　四平方和同时给两种相似

任取 $d=a^2+b^2+c^2+e^2>0$。在 $E^r$ 上采用 W1270 的四阶整块，向量内积扩大 $d$ 倍，各块行列式为 $d^2$，故在 $\operatorname{Sym}^r U$ 上乘 $d^{r/2}$。在 $F^2$ 上写 $z=a+\mathrm ib,\ t=c+\mathrm ie$，用
$$
                     N=
                \begin{pmatrix}
                      z & -\bar t\\
                      t & \bar z
                \end{pmatrix}.
$$
这里的每个条目都是 $F$ 的真实整自同态。相对于积主极化的 Rosati 对合是共轭转置，故
$$
                       N^*N=dI,\qquad\det N=d .
$$
亦可在 $F(\mathbb C)=\mathbb C/\mathbb Z[\mathrm i]$ 的标准面积形式上直接计算。于是两种极化都扩大 $d$ 倍，$H^{2,0}(F^2)$ 上的作用为行列式 $d$，在共轭线上也为 $d$。合成同源 $M_d:A\to A$ 次数是 $d^n$，在 $W$ 上乘 $d^p$。

按 W1270，允许复合平移，将 $L$ 的拉回调为 $L^d$。把第一节固定的向量丛差用同源拉回再给读数乘有理系数 $d^{-p}$。由有限同源的挠特征分解及投影公式，实际费用至多为原各份丛在全部零次扭转下最大费用之和乘 $d^n$，得 (1) 的上界。平移不改变所用上同调或扭转的最大值。

## 三　低一层也有同一精确下界

对任意光滑丰沛除子 $B$ 和 $m(p-1)\ge n$，用 [XIV](./jets-XIV.zh.md) 代替 W1269 中 W1266 的输入。乘 $q$ 同源后，一份非余级一读数的丛 $G$ 满足
$$
  h^2(\mathcal E nd_0 [q]^*G)
          \ge q^{2n}h^0(A,\mathcal O(B))-1-h^0(A,K_A).
$$
末两项合为常数 $2$。除以 $q^{2n}$ 再取挠点均匀平均，完全如 W1269 得对于每一份 $Q\in\operatorname{Pic}^0(A)$，
$$
  h^2(mB,\mathcal E nd_0G\otimes Q)\ge h^0(A,\mathcal O(B)).
$$
对一份给出 $\alpha$ 的丛组，至少一份丛的读数不在复化的余级一，故 (1) 的下界成立。这一段同样适用于任意复阿贝尔簇，不需前两节的特别因子。对于厚度门槛的变化，四维降至四层、六维降至三层。

最后，实环面上的 $N$ 在积平坦度量下全部奇异值都是 $\sqrt d$，四阶块亦然。故 W1271 对沿整除关系的极限证明完整适用于本例，且允许每个正整数倍率。
