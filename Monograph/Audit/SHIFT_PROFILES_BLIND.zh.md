# 第五章自适应移位宽度与二分之一常数独立复现

**第四关通过。** 入口 `ShiftProfiles.Main`。从研究提交 `084c682fdabdd61b3dacb44b6bfecb195a22f322` 取 [ADAPTIVE-HALF](../../MultiplicationBudget/general-degree/ADAPTIVE-HALF.md)，SHA-256 为 `3027b741becc26d5c0aeb2a1d6badf561ad6c569d3aa96f8f72519be9b2f6351`。按原稿主定理核对输出模型、量词、常数和允许的中间升次。独立点、切口与原始门变分沿用已核验的上游。

## 结论及证明核对

令 \(T=\log_2m\)。对每个 \(c<1/2\)，存在依赖 \(c\) 的预算阈值，此后对每个整数 \(r\ge m^2-cm^2/T\)，有一个非零有理多项式同时在预算至多 \(m\)、输出次数恰为 \(r\) 的全部真实系数向量上取零。`independent_upper` 的辅助次数参数 \(b\) 在充分大预算的量词之后，`obstruction` 取 \(2^m\) 接回真实模型，中间次数无需以 \(r\) 为界。`bounds` 对任意逐点处于 \(d,D\) 之间的整数序列 \(a\) 给出
\[
 1/2\le\liminf\frac{(m^2-a(m))T}{m^2}
 \le\limsup\frac{(m^2-a(m))T}{m^2}\le1.
\]
未在 \(c=1/2\) 处断言统一有理关系，也未据此断言极限等于一。

1. 原稿的宽度 \(D_r(W)\) 在本包按 \(S_r(W)=(r+1)D_r(W)\) 计。短移位维数的增量单调不增。将低部 \(UP_r\) 与 \(gVP_{r-h}\) 比较，后者和次数至多 \(a+r\) 的交维数最多 \(r+1\)。约去共同基数得到
   \[
   S_r(W)\ge S_r(U)+(1-h/(r+1))S_r(V)-h.
   \]
   `branch` 在任意子空间上取原程序时间基的阶梯行。短移位独立行及固定系数的增费统一受控，最后一个合格的候选门给两个前驱空间。若此前候选数为 \(b'\)，单个余维至多 \(b'+c_i+B\)，二者和至多 \(2b'+c_i+B\)。高于第一操作数次数的强制行在两个分支间互补，不能在总额中重复收费。
2. 离散层号按最低可容纳位置分配，条件为 \(2\ell L_j\le2d_0+c_i\)。先前各层不满足条件，提供回退余量。尾部累计宽度的离散凸性与几何增长结合，用 \(\beta^{\ell+2}=2\) 吸收取整损失。`Uniform` 保留对所有允许余维子空间的量化。
3. `first_expand` 将足够大的移位维数直接用于第一对批次。截断后的锚行集合记作 \(B'\)。在落选行上求导并以次数间隔分离高部，得相关子空间的 \(r\) 移位维数至多 \((|B'|+1)(2r+1)\)。宽度下界强迫其严格超过 \(s(2r+1)\)，故 \(|B'|\ge s\)。此处绕过原稿辅助式 (2) 的通用扰动引理。后续批次取既有的 \(3/2\) 增长界。`Terminal` 用剩余门和 \(m-2a\) 的切口排除提前达到过高层号。`Parameters.length` 核对 \(n\le m\) 时有效程序仍长至所需切口，支持原始模型的少门情形。
4. `finite_estimate` 在明确有限参数条件下，给任意实 \(z\) 的势函数下界
   \[
   (2\ell z-2d_0-\ell)(m-4a)-J\ell z^2+r\le m^2+4m+1 .
   \]
   取 \(z=m/(2(\ell+2)T)\)，\(J=\lfloor 2(\ell+2)T\rfloor\) 确保 \(Jz\le m\)。代入 \(a\le\gamma m,\ d_0=\gamma m/T\)，`profit_bound` 得主系数 \(\ell(1-8\gamma)/(2(\ell+2))-2\gamma\)。该系数可在给定预算序列之前选为严格大于 \(c\)，而线性误差除以 \(m^2/T\) 趋零。最后上界经 `Variations.bounds` 接前向构造。

## 复验

私有副本使用已核验的 `Legacy4371` 核心及全新包输出目录。

```bash
export LEAN_NUM_THREADS=1
python3 -IB ShiftProfiles/check.py --core-build "$CORE" --build-dir "$PWD/checked" \
  --report "$PWD/records.json" --replay-lock "$PWD/local-replay.lock"
```

Lean 4.37.1 `6be762c4573d467cf3159beda61a8e74cc269a36`，mathlib `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`，`--trust=0 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false`。独立复查源码字节、编译和 `leanchecker -v` 重放的模块名多重集，194 项均各一次。上游含 11 个 Connections、24 个 BudgetAsymptotics、43 个 TaperedConstruction、29 个 ReverseBounds、20 个 CutRanks、31 个 Variations。本包 36 源，394 个互异常量，含 326 个定理常量和 134 条具名证明。按行号和名称核对 TSV 的公理及局部直接依赖。377 项依赖三项标准公理，11 项无公理，5 项仅 `propext`，1 项仅 `propext` 与 `Quot.sound`。

|对象|SHA-256|
|---|---|
|36 份 Lean 源与 check.py 的文件名到摘要映射|`2e881a8da0ea35e4acf34641534d10b59b99200f53934379ee3b7780bf433c8d`|
|158 个上游模块名到摘要映射|`75ade998702b149540239323efa9a165a0054b6c837c6410b342ca410041346f`|
|`AUDIT.json`|`e76414f74c0a1dd183b43511dde270fadf0d0c14e918b0bfdd8a4d24eb108ee8`|
|`DECLARATIONS.tsv`|`9e2d8a0bad70a1feca0c01db6f6c3c7d276b07ac062de203dd5b976a2a8d6259`|
|独立生成逐常量记录|`5f06ffb75e69f13a61fd98832ac32f5110abdd4c916b564202f631d4290edb75`|

两项映射按键排序，以紧凑 JSON 散列。外部应用 `Outside.lean` 取 \(499/1000\) 的显式阈值及 \(\lfloor(d+D)/2\rfloor\)，摘要 `fad35662050c7aefb6daf8dbb0cc7f9cdd49e46576a13ead565a6e0e7a04a9b8`。两条证明按同一严格选项编译、打印公理并重放，仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

```lean
module
import ShiftProfiles.Main

open Filter MultiplicationBudget
open AlgebraicBoundary SecondTerm Variations
noncomputable section
namespace Outside

theorem near_half :
    ∀ᶠ m : ℕ in atTop, ∀ r : ℕ, (m:ℝ)^2-(499/1000:ℝ)*m^2/T m ≤ r →
      ∃ q : MvPolynomial (Fin (r+1)) ℚ, q ≠ 0 ∧
        ∀ v ∈ exactOutputs m r, MvPolynomial.aeval v q = 0 :=
  ShiftProfiles.obstruction (by norm_num)

def middle (m : ℕ) := (d m + D m)/2

theorem average :
    1/2 ≤ liminf (measured middle) atTop ∧
    liminf (measured middle) atTop ≤ limsup (measured middle) atTop ∧
    limsup (measured middle) atTop ≤ 1 := by
  apply ShiftProfiles.bounds
  · intro m
    have := d_le_D m
    unfold middle
    omega
  intro m
  have := d_le_D m
  unfold middle
  omega

end Outside
end
```
