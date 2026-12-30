# 固定一个辅助阿贝尔簇，能否代替所有临时来源

这里暂不要求对应已经代数。对象是复阿贝尔簇幂的有理 Hodge 结构。记 $A$ 为固定正维复阿贝尔簇，$M\subset H^n(A^r,\mathbb Q)$ 为任一有理不可约成分。记
$$
 c_{\mathrm{ab}}(M)=
  \min\{m:\ M((n-m)/2)\text{ 出现在某一复阿贝尔簇的 }H^m\}.
$$
上式只取与 $n$ 同奇偶的非负次数。允许对每个目标临时更换来源，幂数不限。若只用 $B$ 的各次幂，记为 $c_B$。

**定理。** 对每个 $A$，存在一个只依赖 $A$ 的有限维复阿贝尔簇 $A^\sharp$，含有 $A$ 作为等源因子，并且
$$
   c_{\mathrm{ab}}(M)=c_{A^\sharp}(M)
$$
同时适用于 $A$ 所有幂上的所有 $M$。更强地，这个等式对 $A^\sharp$ 自己各次幂中出现的每个目标仍然成立。在每一个次数上，任意阿贝尔簇能提供的相应扭转都可由 $A^\sharp$ 的幂提供。这里给出的是一件同时装下全部答案的对象，未要求它维数最小。

## 1　指定测试和分块

取 $G=\operatorname{Hg}(A)$，$H=G^{\mathrm{der,sc}}$ 为导群的单连通覆盖，$Z=Z(G)^\circ$。$H\times Z\to G$ 是有限中心等源。Hodge 圆余特征在该覆盖上有唯一的有理提升，记成 $(u,z)$，分别在导群和中心侧。实际圆周的提升先在实群上考虑，若须放入固定极大环面则在复数上作共轭。有限倍可以清分母。

选有限 Galois CM 域 $L$，使它同时截断 $H$ 的基根系上的 Galois 作用及 $Z$ 的余特征格作用。其存在性将在[第二份](./02-realization.md)核对。记 $\Gamma=\operatorname{Gal}(L/\mathbb Q)$，$c$ 为复共轭。对 $\tau\in\Gamma$ 取提升的系数共轭 $(u_\tau,z_\tau)$，导群一侧只需选 Weyl 轨道中的代表。取
$$
                   u_{c\tau}=-u_\tau,\qquad z_{c\tau}=-z_\tau .
$$
定义 $\Gamma^+$ 为每对 $\tau,c\tau$ 各一枚代表组成的集合，$W_H$ 为 Weyl 群。测试位置取为
$$
                  I=\Gamma^+\times W_H .
$$
测量一次权 $(\lambda,\chi)$ 所得向量是
$$
       s(\tau,w)=\langle\lambda,w u_\tau\rangle+
                         \langle\chi,z_\tau\rangle .
$$
保留全部 $w$，哪怕两位置恰好重复。所有坐标都是 $\pm1$。省去的半数位置由同时取相反数恢复。

## 2　仅一次有限操作

令 $S$ 为全部一次权的测试向量，$D$ 为在每个 $\tau$ 的整块内为常数的全部有理向量。定义
$$
             S^\sharp=\{\pm1\}^{I}\cap
                    (\operatorname{span}_{\mathbb Q} S+D).
                                                               \tag{1}
$$
这个公式允许每块有自己的常数。它没有给同一块中的各个 Weyl 位置独立更改常数的自由。

导群的有理权格向量 $\lambda$ 在测试上的线性像是
$$
             F_\lambda(\tau,w)=\langle\lambda,w u_\tau\rangle .
$$
$W_H$ 在导群空间上没有非零固定向量，所以每块平均为零。导群每个绝对简单因子都被某一处 $u_\tau$ 非平凡投影；该因子上的 Weyl 轨道之差张满其余特征空间。故 $F$ 单射。一次权生成 $G$ 的整格，有限中心等源并不改变有理张成。因此
$$
         \operatorname{span}_{\mathbb Q} S+D=\operatorname{im}F\oplus D .
$$
每个 $s\in S^\sharp$ 有唯一表达 $F_\lambda+d$，$d\in D$，暂时 $\lambda$ 只保证有理。第二份的工作是证明所有这些符号确实是同一个真实阿贝尔簇的一次权。第三份将证明任一外来的辅助阿贝尔簇在此处都不能越出 (1)。

## 3　计算结果

由[权的主导路径](../HodgeWidth/02-path.md)，同一符号表的任一目标最高权，最低发生次数恰是写成表中字母之和的最短长度。对原来 $M$，先取其任一绝对成分的最高权的测试向量 $x$。于是
$$
 c_{\mathrm{ab}}(M)=
            \min\{m:\ x=s_1+\cdots+s_m,\quad s_i\in S^\sharp\}.
$$
目标有已知可行上界 $n$，故这是有限的精确计算。在坐标上，(1) 重做一次不再改变答案，因为 $S\subseteq S^\sharp\subseteq\operatorname{span}S+D$。[Lean 检验](./KSFinalUsLetters.lean)包括该幂等性。真正的几何结论还要核对 $A^\sharp$ 的联合群与原来那些测试的关系，不能从符号表自身的幂等性直接推出。
