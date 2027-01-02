# RotorProof 核验范围

[660](./660-clifford-words.zh.md) 式 (1) 在 $F_*=c\wedge c$ 的同时满性，其点态矩阵推导由 Lean 单独核验。此页说明实形式、矩阵及权重的对应。

## 输入与输出

$R$ 为特征零带对合的交换域，应用时为复数及复共轭。$I$ 是有限线序指标集，$D$ 是非空有限指标集。给每个 $i\in I$ 一张 $D$ 阶矩阵 $C_i$，假定
$$
  C_i^\dagger=-C_i,\qquad C_i^2=-1,\qquad C_iC_j=-C_jC_i\quad(i\ne j).
$$
以 $C_T$ 表按升序取的矩阵字。所有奇数大小的子集 $S\subseteq I$ 组成 OddRow。取非零 $u$ 满足 $\bar u=-u$，再给每个 $i\in S$ 一份非零实数 $d_{Si}$，这里实指在对合下固定。输入为任意实列 $y_S$。

[RotorMain](./RotorProof/RotorMain.lean) 的 Rotor.Block.lift 得到一组斜 Hermite 矩阵 $X_i$，使全部列同时相等
$$
  \sum_{i\in S}u^{\lfloor |S|/2\rfloor+1}d_{Si}
               \operatorname{Tr}(X_i C_{S-\{i\}})=y_S .
$$
作几何应用时 $|I|=2n, |D|=2^n$。取 $u=\mathrm i/(2\pi)$，并令 $m=(|S|-1)/2$，
$$
      d_{Si}=(-1)^{\#\{j\in S:j<i\}}\frac{(2m)!}{m!}.
$$
符号来自 $e^i\wedge e^{S-\{i\}}$，阶乘来自 $F_*^m$ 的升序展开及式 (1) 的分母。

## 推导

* [RotorSwap](./RotorProof/RotorSwap.lean) 从三个矩阵关系证明任一字的酉性及单枚与偶字的交换号。[RotorTrace](./RotorProof/RotorTrace.lean) 以一个有差别的下标作共轭，推出不同偶字的迹正交和相同偶字的精确迹。
* [RotorInverse](./RotorProof/RotorInverse.lean) 对任意非零系数 $a_{Si}$ 构造同时右逆。每个奇集只向其最小指标贡献 $y_S C_{S-\{i\}}^\dagger/(|D|a_{Si})$，逐项求和即得 $X_i$。
* [RotorMirror](./RotorProof/RotorMirror.lean) 从换序得到长度 $2m$ 的字伴随号 $(-1)^m$。[RotorReal](./RotorProof/RotorReal.lean) 证明若 $\bar a_{Si}=-(-1)^m a_{Si}$，上述同一右逆的输出已斜 Hermite。RotorMain 把实际权重代入。

[脚本](./RotorProof/verify.py) 在固定依赖下，用 Lean 4.37.1、单线程、零信任、警告作错误，向临时目录重建七个模块，检查 18 条声明仅用标准三公理以内的依赖、17 条从最终定理出发的证明项路径，再作本地和全新内核重放。[日志](./RotorProof/AUDIT.txt) 记录范围与源哈希。

从外乘和收缩得到几何 Clifford 输入、微分形式的阶乘约定、解析右逆的邻域延伸、短时间偏微分方程和整体丛的存在性均保留为手证。
