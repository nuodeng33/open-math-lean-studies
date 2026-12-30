# 单点二项式的最小长度

本目录对应 [43 第四节](../HodgeTwo/43-one-point.md)。形式化对象是除子半平方在模 p 时全为零的**算术支路**。这里既检查首个长度，也检查普通整数二项式对高位变化是否敏感。几何核的存在性、有限秩公式的几何推导以及整霍奇群解释仍是手证。

设 $p$ 为奇素数，$n=u+1$。模 p 可行条件为 $(1-n)t^2=1$。实际计算的整数是
\[
      \binom{n+((n+1)R-nt)^2}{n-1},\qquad p\mid R ,
\]
其中 $t$ 可取任意整提升。对应[有限秩公式](../HodgeAlternative/23-finite.md)。$R=0$ 在此只表示把上标写为 $n+n^2 t^2$ 的代数检验，不对应秩零的几何输入。

* [FirstLength](./FirstLength.lean) 的 `OnePoint.optimal` 证明，当 $p>7$ 且 $p\equiv3\bmod4$ 时，首个可行长度就是最小非平方加一，该长度下每一枚根给出非零首位二项式。
* [AllDepths](./AllDepths.lean) 的 `OnePoint.first_length_all_depths` 同时证明任意正深度 $a$ 都可解 $p^a\mid ut^2+1$，并在所有这些解和 $p\mid R$ 时得到上式不被 p 整除。单独的 `First.integral_choose` 允许负的 t。
* [Exceptions](./Exceptions.lean) 的 `OnePoint.odd_exceptions` 判定奇素数中哪些存在首位可行且上式为单位的长度，恰为三和七之外的全部奇素数。`Forbidden.loss` 对三、七的每个长度和每个整提升给出整除性。此处只断言至少损失一枚素因子。手证另行给出达到这一损失和最短长度的具体例子。

最小非平方的 Lean 证明简化了 43 中的平方根分支。假设 $p\le(u-1)u+1$，用 $u-1$ 除 $p-1$，所得商必须是非平方，否则 p 分成模 p 的两个非零平方之和。故商只能等于 u 且余数为零。再用 $p=(u+1)(u-2)+3$ 排除。随后用 $u(u-1)+1<p$ 直接控制上标的个位。高幂提升使用
\[
   t'=t\left(1+\frac{p+1}{2}(ut^2+1)\right),
\]
每次把误差的 p 整除度至少提高一阶。最后只用 Lucas 定理读取实际二项式的首位。

## 核验

在本目录运行 `python verify.py`。固定依赖默认取相邻的 `Lean/.lake/packages`，也可用 `--packages` 指定。脚本核对固定版本，复制四份源文件到独立临时目录，以 Lean 4.37.1 单线程及信任级别零编译。检查 [34 项声明](./OnePointAudit.lean) 的公理和 [26 条证明引用路径](./PATHS.txt)，再运行逐模块及空环境回放。路径观察器独立运行，不作为证明输入。
