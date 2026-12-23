# 第五章　指定实权分布的有限预算阻碍独立复现

**第四关通过。** 对照研究提交 `084c682fdabdd61b3dacb44b6bfecb195a22f322` 的 [PROB-PACK](../../MultiplicationBudget/general-degree/PROB-PACK.md) 首段命题及第 1 至 5 节，SHA-256 为 `1d7d10c4a60422fd9f09352e660a5304034136df9673c25d467fdb809177131b`。

## 量词复核

1. [Raw.lean](../DiffuseObstruction/Raw.lean) 定义 `DiffuseObstruction.Prefixes`。任意特征零域上的原始程序从 \(1,X\) 出发，每一步新增旧空间外的真实乘积。`Prefixes.route` 只在给定程序之后交换操作数次序并取已发生的有限最大乘积次数。未对程序族假定统一的中间次数上限。`raw_witness` 要求输出 \(y\) 次数 \(r\)，第 0 至 \(r\) 行系数在有理数上代数独立。
2. 固定 \(\gamma>0,\ C\ge0,\ \eta>0,\ C_0\ge0\)。原始切口 \(p\le(1-\gamma)n\) 的每个支撑次数都有非零读出。`Probability` 允许任意实非负质量，和为一。`weightAt` 归并同值标签，`convolution` 在所有有序样本上对质量乘积求和。上界为 \(C_0/n\) 及每个整数 \(L\ge C\log_2n\) 的 \(n^{-2-\eta}\)。
3. `weighted_conflict` 在确定层数后固定 \(L=2^{j+q}\) 再有限化实权，`finite_law` 同时给单点、此长度卷积各至多两倍损失。对每一项复制 \(\lfloor(N+|A|)\mu_i\rfloor\) 次，总数至少 \(N\)。预先取 \(N\) 大到 \((1+|A|/N)^L\le2\)，因此无理权重也可用。尾项的余量由 `Decay` 给出。这里没有交换“存在一个分母”和“对所有卷积长度”的次序。
4. 任取实 \(D\)，先取正整数 \(K>D\) 和充分大的 \(h\)，使 \(\gamma h\ge K+2,\ 32h\ge2C_0,\ \eta h\ge2\)。设 \(E=n^2+4n+1-r,\ g=\lfloor n/h\rfloor,\ k=n-g\)。在 \(E\log_2 n\le Dn^2\) 下，费用上限 \(f\) 提供 \(E\le Kgf\) 与 \(p+(K+2)g\le n\)，故 \([p,k)\) 至少有 \(g\) 个可用门。`conflict` 用参考值 \(r_*=n^2+4n+1\) 先取得尺度证书，再把低端阈值降至真正的 \(r\)。秩矛盾用的是这个 \(r\)、实际费用和真实可达终点。参考值处无需存在独立输出。
5. `bounded` 得统一 \(N\)，超出 \(N\) 后无此见证。`sequence_bound` 用大 \(O\) 假设取尾段常数，补上有限前段预算上确界，故可允许域、操作数、切口和初始分布逐项变化。`impossible` 与首段序列命题相符。

## 独立编译、重放与复用

私有目录 `~/mf25-4371/bmbudgetBlind.Is6a78Hw/DiffuseObstructionRepro`。Lean 4.37.1 `6be762c4573d467cf3159beda61a8e74cc269a36`，mathlib `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`，核心 `~/mf25-4371/legacy.2tg5hBeF/v3clean`。

本次从源**重新编译并逐个重放 13 个本地模块**。另有 260 项传递依赖复用Pools（246 项）、SharpLimits（14 项）中已独立清洁编译并逐一重放的结果。对全部源与直接导入边重算闭包。每个复用模块的源、直接依赖摘要、编译产物及原独立复验记录均按 `PROVENANCE.json` 逐一核对。检查本地与复用模块的日志多重集，无多计和漏项。校验选项 `--trust=0 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false`，用 `leanchecker -v` 重放。重算的 `AUDIT.json`、`DECLARATIONS.tsv` 与冻结版逐字节一致。本地 129 个互异常量含 37 个源码具名证明和 95 个定理常量。120 条用三项标准公理，1 条仅用 `Quot.sound`、`propext`，8 条仅用 `propext`。

同一核验链上使用空 `checked` 目录复算。若单独从全空目录重建所有依赖，用 [包内命令](../DiffuseObstruction/README.zh.md) 即可。

```bash
export LEAN_NUM_THREADS=1
python3 -IB ../chain.py verify DiffuseObstruction >build.log 2>&1
python3 -IB cross.py
python3 -IB ../chain.py seal DiffuseObstruction
```

|对象|SHA-256|
|---|---|
|13 个 Lean 源及 check.py 的文件名到摘要映射|`5232b6eeffce6b84f546bed1424a6e3a9ee17c0b1c81c7566a0786ccaef4b21c`|
|260 个上游模块名到摘要映射|`0372175cf9c8524f55f9028359a0ac8ca3faebf6c3dcd7e3fac88e1279540509`|
|`AUDIT.json`|`8c728863a01f04e16eaf0b70ef620d686664529743d2f841d53addafbf0b3066`|
|`DECLARATIONS.tsv`|`357f24c17213a22b3ca475395f395417d1c576ba51e665228e059f327f422c44`|
|独立 `records.json`|`31d26583cec96a63dde1fe42669d94316c996df8700ad51833c14a1c8e3d7e87`|
|`GRAPH.json`|`1a56a90227dfbd00cf327cd399f8b57a2b511135976207bb9bb9874ee38a9316`|
|`PROVENANCE.json`|`7f0341298c1285c9266a137884e451fc5a9db6dde486fcf498c49ae2e3532105`|
|`cross.py`|`e4912db277d6cddc3f7b088bc8ac3c64135fb47cb4f128b8df518a1680325410`|
|`../chain.py`|`47884577532506ed955647879151a852f57f9a19b63d540ad8064905a6670b4c`|
|`ARTIFACTS.json`|`84e13b46c858c72a374dc95af4b92b82d08b2c990e57ae3acdcba8054c9f8b8a`|
|`SEALED.json`|`cac2fdb1b741980ced5cac17bbf98e4c8f61e5b7524571586981b149af220a18`|

前两项映射取按键排序的紧凑 JSON。

## 外部复用

`raw_strict` 对每个实 \(D\) 先取统一预算阈值，然后量化任意原始域、程序及分布，推出 \(Dn^2<E\log_2n\)。外部命题不以 `Witness` 为输入，直接通过 `raw_witness` 和 `bounded` 连接两端。 以下 `Outside.lean` 以相同选项通过编译、公理打印及模块重放，仅用标准公理。文件 SHA-256 为 `280355ab6e36cb16c292a24047a248fecc0689f4a86e5270ed58c5e609482985`。

```lean
module
import DiffuseObstruction.Main

open MultiplicationBudget Filter Polynomial
open BudgetAsymptotics.Circuit CutRanks Variations SecondTerm DiffuseObstruction
namespace Outside

theorem raw_strict (D C₀ : ℝ) {γ C η : ℝ}
    (hg : 0 < γ) (hp : 0 ≤ C) (he : 0 < η) (h₀ : 0 ≤ C₀) :
    ∀ᶠ n : ℕ in atTop, ∀ (r p : ℕ) (F : Type) (_ : Field F) (_ : CharZero F)
      (V : ℕ → Space F) (y : F[X]), Prefixes V n → y ∈ V n → y.natDegree = r →
      AlgebraicIndependent ℚ (fun i : Fin (r+1) => y.coeff i.val) →
      (p:ℝ) ≤ (1-γ)*n → ∀ (S : Finset ℕ) (μ : S → ℝ),
      (∀ d ∈ S, ∃ f ∈ V p, f ≠ 0 ∧ f.natDegree = d) →
      Probability μ → (∀ i, μ i ≤ C₀/n) →
      (∀ L : ℕ, C*T n ≤ L → ∀ z, convolution (fun i : S => i.val) μ L z ≤
        (n:ℝ)^(-(2+η))) → D*(n:ℝ)^2 < ((totalCost n-r:ℕ):ℝ)*T n := by
  obtain ⟨N,h⟩ := DiffuseObstruction.bounded D C₀ hg hp he
  filter_upwards [eventually_gt_atTop N] with n hn
  intro r p F _ _ V y steps hit deg ind early S μ sub law mass tail
  exact lt_of_not_ge fun le => hn.not_ge (h n r
    (raw_witness steps hit deg ind hg early sub law mass h₀ tail) le)

end Outside
```
