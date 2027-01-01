# ThinCharge

本包核验 thin-VII–VIII 中奇方向的有限维线性代数。它给出任意长张量幂的确切链同伦和两个秩不等式。系数为复数，全程使用通常的共轭转置。所有条目与次数由调用者提供，不以张量上的消失结论作假设。

## 从 Lefschetz 表到方阵

主入口是 `ThinCharge.Packet.from_lef`。在一组正交归一的齐次基上给整数次 $u$ 和位移二的矩阵 $L$。`Lef` 指 $L^j$ 在 $d-j$ 次单射、到 $d+j$ 次满射，对每个自然数 $j$ 都成立。这是对矩阵的明确假设。任意 $D\ne0$ 具有奇位移 $\ell$ 且与 $L$ 交换。若 $a,b$ 是互逆的保次矩阵，并且
\[
                     b(aD^2 b)^*a
\]
与 $L$ 交换，Lean 从上述条件推出 $\ell>0,D^2=0$，不要求输入原始分解。先取第一枚非零列所在的最低次数，分别在中次上、下用硬 Lefschetz 的两向条件排除负位移。对伴随搬回项再用一次即可。相同的检验也适用于 $DE+ED$，见 `pair_odd`。该入口只需两枚位移正及对应的伴随搬回条件，无需先假设两枚算子本身交换 $L$。将稳定子搬到最小范数点后，其伴随仍稳定及其与 $L$ 交换这一环由手证给出。

## 张量幂的两个秩

另一个入口 `from_odd` 只用 $D^2=0$ 和奇位移。令 $S$ 是各槽奇偶号。程序从矩阵 $D$ 取内逆，作反对称化及归一，构造 $h$ 及 $C=1-Dh-hD$ 的矩阵分解。以 $b$ 表基底大小，所得中间空间大小恰为 $r=b-2\operatorname{rank}D$。对所有 $n$ 递推
\[
 \partial_{n+1}=D\otimes1+S\otimes\partial_n,\qquad
 H_{n+1}=h\otimes1+SC\otimes H_n,\qquad C_n=C^{\otimes n}.
\]
起点是单位线。Lean 证明 $\partial_n^2=0$、$\partial_nH_n+H_n\partial_n=1-C_n$、$\operatorname{rank}C_n\le r^n$，以及微分和伴随的位移分别为 $\ell,-\ell$。在全部闭列 $F$ 和闭行 $G$（$\partial_n F=0,G\partial_n=0$）上有
\[
 GF=GC_nF,\qquad
 \operatorname{rank}(GF)\le\operatorname{rank}(C_nF),\qquad
 \operatorname{rank} F\le\operatorname{rank}(C_n F)
                          +\operatorname{rank}(\partial_n^*F).
\]
不要求 $F$ 保次的三式分别见 `pairing`、`ghost_rank`、`closed_rank`。组合入口 `Bounds` 在 $F$ 保次时合报这些结论和伴随的位移。最后一式是把 $F^*F$ 沿同一链同伦分为两项后用秩的次可加性。若矩阵 $F$ 的输入标号也给了次数且它保次，则后一项确往低 $\ell$ 次移动。

这里的 $C$ 可以是非正交的投影。手证 thin-VIII 中按分次正交分解选择逆时，$C$ 即调和投影；Lean 构造没有要求它与霍奇群交换，也没有证明由它得到的每个极限公式。尚未形式化的是从几何得到有限张量组、超群不变量定理、最小范数论证、紧群积分和一般霍奇猜想。

## 回放

Lean 4.37.1，使用固定 mathlib 及其依赖。运行

```powershell
python verify.py --packages <.lake/packages 的绝对路径>
```

程序会在独立空目录用 `--trust=0 -j1 -DwarningAsError=true` 重编全部本地模块，核列明的 69 个声明（其中定理 56 条），检查 55 条真实定理依赖路径，逐模块重放，再运行 `leanchecker --fresh ThinChargeAudit`。只准许 `propext`、`Classical.choice`、`Quot.sound`。观察器 PATHS.txt 不参与任何定理的导入。所附 AUDIT.txt 为实际回放结果。未从源自行重编整个 mathlib。
