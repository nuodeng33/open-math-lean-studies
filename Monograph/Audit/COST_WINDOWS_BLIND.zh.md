# 第五章窗口内恢复原费用与候选数的独立重建

**第四关通过，范围限于下列声明。** 核对研究提交 `084c682fdabdd61b3dacb44b6bfecb195a22f322` 的 `MultiplicationBudget/general-degree`。

- `SECOND-TERM.md` 原文 SHA-256 为 `6773bcf8b9aa11b0f1253c1bab3fbb1e498c7ebbd0c055436cc5c97a586840ea`。
- `ROLLING-POOLS.md` 原文 SHA-256 为 `2c6de609ba958997f2aa21ca42a68f9c1828133337cf9d1f07a671c95a0a2592`。

## 原稿与 Lean 结论

核对 SECOND-TERM 第 3 节式 (9) 前后的局部化及 ROLLING-POOLS 的候选阈值。`barrier_of_rank` 从实际截面 D 的秩条件得到阈值屏障。严格高于阈值与不低于阈值两个计数分开，后续旧表须含 D，且相应费用小于 d。阈值的存在由使用者另证。

`localized` 对两道屏障用同一行集。保留窗口内的 Y，至多损失 2d 行，支撑限制在 A 与左开右闭对数区间的交集。恢复的费用逐行不得低于原费用，所得余量至多为全局余量加 4Kd 再加全表恢复差额。这只给局部的有限估计。

`qualified` 要求窗口包含于 W、3|W|+8d 不超过四倍窗口大小、0<θ≤2、K≥1 以及余量上界不超过 (θ/3616)⁴·3|W|K/4。原费用除以 K 在开区间 (2−θ,2−θ/2) 的候选数至少 θ|W|/8。空 W 时结论允许零。外部测试在非空集合上从更直接的余量界取出真实候选，严格保留两个端点。未据此断言对一般序列必有适用屏障和余量界。

## 独立核验

私有目录 `~/mf25-4371/bmbudgetBlind.Is6a78Hw/CostWindowsRepro`。Lean 4.37.1 `6be762c4573d467cf3159beda61a8e74cc269a36`，mathlib `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`。新建空构建目录，复用经独立清洁重建及逐项重放的上游共 255 个模块，按来源分为CostFlatness（12）、CostTransport（13）、LocalFlags（19）、Pools（180）、ProjectiveSections（19）、StableProfiles（12）。核对导入闭包、源文件、编译产物和各自的复验记录。核心源摘要 `987529b58cb5ff4d43152c9d2b4f3c43e099f4c5927b617cccd55462bdc6961c`。

重新编译本包 8 个模块，全部通过 `--trust=0 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false` 和逐模块 `leanchecker -v`。逐个核对 `#print axioms`、直接依赖与声明位置，共 72 个互异常量，含 49 个定理常量，其中源码具名证明 25 个。67 项使用 Classical.choice、Quot.sound、propext、1 项使用 Quot.sound、propext、4 项使用 propext。重算的 `AUDIT.json` 与 `DECLARATIONS.tsv` 和形式化工作树逐字节一致。

在保留源与独立上游的私有副本中，从空的 `checked` 开始可按以下命令复核。全量重建上游用[包内命令](../CostWindows/README.zh.md)。

```bash
export LEAN_NUM_THREADS=1
python3 -IB ../chain.py verify CostWindows >build.log 2>&1
python3 -IB ../chain.py seal CostWindows
python3 -IB cross.py
python3 -IB ../prove.py >outside.log 2>&1
```

## 外部引用测试

以下独立下游模块也已通过相同选项的编译、公理检查和单独重放。

```lean
module
public import CostWindows.Main

open MultiplicationBudget StableProfiles CostWindows
public section
open scoped Classical
namespace Outside

theorem paid_candidate {P : Sample} {A : Set ℝ} {K θ : ℝ}
    (h : Supports P P.s A) (one : 1 ≤ K) (many : P.s.Nonempty)
    (pos : 0 < θ) (le : θ ≤ 2) (fit : amount P P.s A K ≤ margin θ*(P.N*K)) :
    ∃ i ∈ P.s, (2-θ)*K < P.c i ∧ P.c i < (2-θ/2)*K := by
  have hp : 0 < P.N := Nat.cast_pos.mpr (Finset.card_pos.mpr many)
  have hc : 0 < ((candidates P.s P.c K θ).card:ℝ) := by
    linarith only [abundance h one many pos le fit,mul_pos pos hp]
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (Nat.cast_pos.mp hc)
  obtain ⟨hm,h₁,h₂⟩ := Finset.mem_filter.mp hi
  have hk := zero_lt_one.trans_le one
  exact ⟨i,hm,(lt_div_iff₀ hk).mp h₁,(div_lt_iff₀ hk).mp h₂⟩

end Outside
```

## 复核摘要

前两项按键排序的紧凑 JSON 取摘要。

|对象|SHA-256|
|---|---|
|本包 Lean 源及 check.py 的文件名到摘要映射|`8148c2628c75d2256d635d2640307a5e8a6dc41be62c757efcd6effd201ce413`|
|上游模块名到源码摘要映射|`9bda783cc896ff2484742eb5120efc9c8c75fcffd4f8915dc3eabd82370443e8`|
|`CostWindows/AUDIT.json`|`987601c7301d78ce8fa0bc8ea24cc1f3cac9f71267d5c64303baa887ccc57ea4`|
|`CostWindows/DECLARATIONS.tsv`|`1d011231dd1e06f4c2a69bb454f7e2545b1b2863da50797a76fa07d0cf83c0a3`|
|`records.json`|`45baa1940ac3a95c5b38e984e6b183de30de48c0a671d78f02072d9f43cae47f`|
|`GRAPH.json`|`447fb26e8cc221f9e9b7db461dc917d2ac6f9eb151fc30fb48b77c5df2e23849`|
|`PROVENANCE.json`|`2303dfacf50f5a5f45628e38c15fb530a3e950b21d62cad81791d796f4dd523d`|
|`ARTIFACTS.json`|`78017c601462f7a92011872ec397aa59c82e406b9638ad4688f34a10ceb5c802`|
|`SEALED.json`|`c23c45d566021ede15efcb38005e2e285319f958ca5403abe2fb05fea1827678`|
|`../chain.py`|`47884577532506ed955647879151a852f57f9a19b63d540ad8064905a6670b4c`|
|`cross.py`|`7f48334d3c8c80086c90cbb0e85eaeae4a5d66508be0c971f4f3ea708e143d46`|
|`../prove.py`|`07fb983b825a0cd379eaf30483419e6f40ab297d1393b49dbb5daa8635291685`|
|`Outside.lean`|`e9c674231b5fe423135b59db654cad4cdcf0bfa56efcae8b113e7c8d33e8211a`|
|`outside.log`|`1e03b31e9a3cc79f82916a11e5f03f582fc2c1f64ee28568f3604cc7e44d3b4d`|
