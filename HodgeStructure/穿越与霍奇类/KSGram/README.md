# 相同四形式的正平方、带符号平方与不可生成性

本包接入第 613 至 615 份的九轴表、原四次张量和复环面的实际周期。入口为 `KSFullGramEnd.lean`。令 $V=\mathbb R^{3,6}$，正三轴按顺序写作 $h,p,q$，九张实二式记作 $A,B,C_0,S_0,\ldots,S_5$，第十张记作 $D=\chi$。坐标从零开始，$C_0=BA$。用
$$
 Q(X)_{abcd}=X_{ab}X_{cd}-X_{ac}X_{bd}+X_{ad}X_{bc},\qquad
 z=-5632\left(Q(A)+Q(B)+Q(C_0)-\sum_{i=0}^5Q(S_i)\right)-1536Q(D).
$$
$Q$ 在反对称二式上是外平方的一半。这里 $z$ 采用上游 `KSFull.zL ℝ` 的定义。等式调用 `KSFull.overField`，并沿证明项追溯到 `KSFull.closedForm`。

## 1. 固定张量，扩大要求共用的周期范围

令 $U\subset\mathbb R^6$ 由依次选出的 $k$ 条两两正交单位负轴张成，考虑两种周期族。

* 在第一族，对所有位于 $\langle h,p,q\rangle\oplus U$ 内的有序正交正单位对 $x,y$，要求同一实二式 $X$ 满足 $JX+XJ^t=0$，其中 $J=E(x)E(y)$。该条件等价于 $JXJ^t=X$。代码中记为 `over U X`。
* 在固定极化的一族，只取 $\langle p,q\rangle\oplus U$ 内的这些周期。`sameFiber` 核对这恰为 $d=1$ 的 `periodV` 坐标，并调用 `KSTorus.allPeriods` 验证每个周期的极化紧复环面。代码中记为 `fixed U X` 和 `fiberAtOne U X`。

对任一族，共用平方正锥允许任意有限个这样的实 $X_i$ 及 $c_i\geq0$ 做 $\sum c_i Q(X_i)$。共用乘积空间允许任意实系数并允许混合楔积 $X\wedge Y=Q(X+Y)-Q(X)-Q(Y)$。`productsEq` 证明该空间等于共用外平方的实线性张成。全部闭包取自坐标张量空间的通常拓扑。

`KSGram.Quartet.boundaries` 对任意四条有序正交单位负轴同时得到以下结论。

| $k$ | 正三轴均参与的族 | 固定极化的族 |
|---|---|---|
| 2 | $z$ 有正整数权的共用平方表示 | 同一表示可用 |
| 3 | $z$ 在共用乘积空间的闭包外 | $z$ 有带符号共用平方表示，却在正锥闭包外 |
| 4 | 由包含关系继承上行的排除 | $z$ 在共用乘积空间的闭包外 |

表中量词要求每个被用到的二式同时适用整个周期族。此处没有证明其中某一单独周期的全部有理霍奇二式满足相同限制。允许逐点改选二式、允许高秩不可约联络和允许任意代数循环，都会改变问题。本包没有由共用二式的排除推出霍奇类非代数。

## 2. 二轴公式和能量

令 $K=\sum u_iS_i,\ L=\sum v_iS_i$，其中 $u,v$ 是前两条单位向量。记 $\mathcal C_F(X)=FXF^t$，$\langle F,X\rangle=\operatorname{tr}(F^tX)$，$F_{ij}=e_{ij}-e_{ji}$。定义
$$
 H=(1+\mathcal C_B)(1+\mathcal C_A),\qquad
 P=(1-\mathcal C_L)(1-\mathcal C_K)H,\qquad
 P'(X)=P(X)-\tfrac12\langle D,X\rangle D .
$$
$P'$ 自伴且 $(P')^2=16P'$。对全部有序指标求和，包含对角零项。自伴性与缩放幂等性给出
$$
 \sum_{ij}(P'F_{ij})_{ab}(P'F_{ij})_{cd}=32(P'F_{cd})_{ab}.
$$
右侧的交替化可逐项计算。对称矩阵共轭项给零，反对称矩阵共轭项给 $-2Q$。用 $R_i=S_i-u_iK-v_iL$ 消去两条轴方向，得到
$$
 \boxed{z=88\sum_{i,j}Q(P'F_{ij})+1280Q(D)+5632Q(LK)+5632\sum_i Q(R_i)} .
$$
每一项对应的二式与 $A,B$ 交换，与 $K,L$ 反交换。`Ortho.unrestricted` 从这些条件推出全族的二式类型与恒等式。总计 $32^2+1+1+6=1032$ 项，不主张项数最少。

对同一空间内任意正交正单位三标架 $x,y,n$，上述每一项还满足 $\operatorname{tr}(P(n)^{-1} X_i)=0$，其中 $P(n)=E(n)D$。`Ortho.liveEnergy` 调用能量包的逐项恒等式与精确收缩值，给出
$$
 \sum_i c_i\operatorname{tr}(G X_i^tG X_i)=4096000,\qquad G=P(n)^{-1}J .
$$
该等式本身不要求先证 $G$ 正定。解释为正定能量时需选定正极化分支。`atAnchor` 取 $u=(0,0,0,1,1,-1)/\sqrt3$，$v=(1,0,0,0,0,0)$，$w=(0,1,0,0,0,0)$，$z'=(0,0,1,0,0,0)$。它在 $1-3t^2>0$ 上直接对应第 613 份的极化
$$
 P(n)=\frac{1+3t^2}{1-3t^2}\left(A+\frac{2t}{1+3t^2}(S_3+S_4-S_5)\right).
$$
独立的 `centerZ`、`centerGood`、`centerSum` 还给出中心处的 4120 项无权形式。矩阵等式验证的是点态平方与原始性，尚未给出不可约丛、曲率积分性、联络的存在或稳定变形。

## 3. 障碍函数与有符号实现

写 $q_Y(T)=-\operatorname{tr}(Y\operatorname{con}(T,Y))$，其中 `KSClifford.con` 保留上游的指标约定。考虑
$$
 \Delta=q_{LK}-q_A,\qquad \Delta(z)=8650752 .
$$
第二式由共用二轴公式逐项求值。具体地，$P'(LK)=16LK$，故 $\sum_{ij}\langle LK,P'F_{ij}\rangle^2=32768$；$D,R_i$ 对此方向正交，$\langle LK,LK\rangle=32$，合计 $88\cdot32768+5632\cdot32^2$。

再纳入单位轴 $M=\sum w_i S_i$。正三轴均参与时，共用 $X$ 与 $A,B$ 交换，与 $K,L,M$ 反交换，故 $\Delta(Q(X))=0$。固定极化时，共用 $X$ 与 $A$ 交换，与 $KB,LB,MB$ 反交换。实际标架检验使用 $q,p$ 以及 $(5q+3u)/4,p$ 等正交对。此时
$$
 \Delta(Q(X))=-\langle A,X\rangle^2 .
$$
因此每个表示都必须满足 $\sum_i c_i\langle A,X_i\rangle^2=-8650752$，并且有一个 $\langle A,X_i\rangle\ne0$ 的项带负权。这条线性约束也排除了正锥的整个闭包。

能否用负权确实实现，需要另一项构造。取 $g=-MA=E(w)E(h)$，为实对称对合。写 $R_b$ 表示在四个协变指标上同时应用 $b$，即 $R_b Q(X)=Q(bXb^t)$。定义
$$
 W_g=\tfrac12(1+R_g)-\tfrac18(R_{1+g}+R_{1-g}).
$$
因为 $h\pm w$ 是零模向量，$(1\pm g)=E(h\pm w)E(h)$，上游的共形恒等式给出 $R_g z=z$ 及 $R_{1\pm g}z=0$，从而 $W_g z=z$。另一方面
$$
 W_g Q(X)=Q\left(\frac{X-gXg}2\right)-Q\left(\frac{gX+Xg}2\right).
$$
`Triple.signedOnly` 把这条公式运用于 1032 项共用平方，得到 2064 个有符号项，逐一验证固定极化三轴族的共用性。反过来，以第四轴 $N$ 替代 $M$，同一公式把固定极化四轴族中的每个共用平方送到两个正三轴参与的三负轴共用平方之差。`Quartet.target`、`Quartet.vanishes` 证明 $\Delta\circ W_{-NA}$ 在此族全部生成元上为零，在目标上仍为 $8650752$。这就排除了实线性张成和闭包。

## 核验

使用 Lean 4.37.1，在本目录运行

```text
python verify.py --packages <mathlib 的 .lake/packages 目录>
```

相邻目录默认为 `Nine`、`KSFull`、`KSSpectral`、`KSMotion`、`KSEnergy`、`KSTorus`。原有同名模块选用 `KSEnergy/KSFullPolarized.lean`，验证器核对其规范化 SHA-256。所有本地模块在空临时目录逐份用 `-j1 --trust=0 -DwarningAsError=true` 编译。审计 238 个本包定理的公理，检查 149 条指定证明项依赖路径，并确认全部 161 个本地模块被审计入口的传递导入覆盖。最后用 `leanchecker --fresh KSFullGramAudit` 从空环境回放。`PATHS.txt` 仅由单独观察程序读取。
