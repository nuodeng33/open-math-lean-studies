# 一次缺口怎样沿整条射线持续

对[第一份](./01-polytope.md)的一份主导整权 $\lambda$，以 $f(k)$ 记最高权 $k\lambda$ 的最低字长。定义 $p(\lambda)=\min\{t\ge0:\lambda\in tP\}$。$S$ 关于零对称并生成整个格，故此数有限且有理。

**定理。** 总有
$$
 f(k)\ge k p(\lambda),\qquad
 f(k)=k p(\lambda)+O(1).
$$
存在 $b>0$ 使 $f(b)=bp(\lambda)$，当 $k$ 充分大时
$$
                          f(k+b)=f(k)+f(b).
$$
因此若 $P\ne Q$，有一整条射线上的来源次数相对于 Hodge 级差的损失至少线性增长。

## 1　射线

把最优有理凸组合清分母，可得 $b\lambda$ 是 $a=bp(\lambda)$ 枚字母的和。零权取 $b=1,a=0$。均值下界说明 $f(b)=a$ 且对任意 $k$ 有 $bf(k)\ge ak$。因 $f(k+b)\le f(k)+a$，非负整数 $bf(k)-ak$ 沿每个模 $b$ 的剩余类单调不增，最终恒定。

若 $P\ne Q$，选 $v\in Q\setminus P$ 为有理点，取正整倍成为格点，再作 Weyl 变换送入主导室，记结果为 $\lambda$。两多面体均 Weyl 不变，故 $p(\lambda)>h(\lambda)$。于是
$$
                 f(k)-h(k\lambda)\ge
                       k\bigl(p(\lambda)-h(\lambda)\bigr)>0
                      \quad(k>0).
$$
每个 $k\lambda$ 都实际出现，见[主导路径](./02-path.md)。在有理 Hodge 结构中取包含它的有理不可约成分，得到对全体幂上固定加性误差的否定。

## 2　不用线性规划的整证法

[Lean 证明](./KSFinalHwRay.lean)给出另一条途径。将字母的非负整数重数列记为 $m$。令
$$
       \mathcal R_\lambda=
       \{(k,m):k\ge1,\ \sum_s m_s s=k\lambda\}.
$$
取逐坐标偏序下的极小元。由 Dickson 引理它们只有有限个；任意可行对之下至少有一枚。扣去它，重数仍非负，且 $k$ 真下降。若余下倍数为零就只添长度，故任一个非零倍数的单位长度都不小于极小元里的最小单位长度。取该最小比值 $a/b$，它已经由一份长度为 $a$ 的 $b$ 倍词达到。

当取自缺失有理点的全部正倍数都不能以 $kn$ 个字母实现时，其中 $n$ 是清分母后的允许高度上界，奇偶已调整，加入相反对又排除所有更短实现。因此 $a>bn$。于是有[显式线性下界](./KSFinalHwGap.lean)
$$
                b\,m\ge bkn+k
$$
对所有 $k\lambda$ 的实际 $m$ 字分拆成立。最后的[最终周期](./KSFinalHwPeriod.lean)只需观察连续 $b$ 个误差的和，它取到最小数后，滑动一步时各首末误差必须相同。

## 3　何处第一次就足以检验

令 $r=\operatorname{rk}\Lambda\ge1$。从 $S$ 选 $r$ 枚线性无关字母 $s_j$ 作有理基，在 $Q$ 的一枚顶点处选 $r$ 个独立取满测试。对 $v=\sum z_j s_j$，其坐标满足
$$
                         Bz=u,\qquad B_{ij}=\pm1,\ u_i=\pm1.
$$
用 Cramer 法则，每个分子和分母均为 $r$ 阶符号行列式。减第一行可知各自被 $2^{r-1}$ 整除。用 Hadamard 上界，令
$$
                     K_r=\left\lfloor r^{r/2}/2^{r-1}\right\rfloor .
$$
可取 $1\le b\le K_r$ 使 $bv=\sum_j a_j s_j$，所有 $a_j\in\mathbb Z$ 且 $|a_j|\le K_r$。不要求这 $r$ 个字母是整格基。

因此若 $P\ne Q$，某个缺失顶点给出一份级差至多 $K_r$、最低次数严格更大且不超过 $rK_r$ 的有理不可约成分。它就在 $A^{rK_r}$ 的上同调中出现。这里估计的是检验“所有最低次数都能达到”这个结构性质所需的范围，没有推出只核对这个单幂上的普通霍奇猜想便决定任意幂。
