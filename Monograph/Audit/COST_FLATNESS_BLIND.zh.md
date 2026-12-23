# 第五章普通费用的平坦度估计的独立重建

**第四关通过，范围限于下列声明。** 核对研究提交 `084c682fdabdd61b3dacb44b6bfecb195a22f322` 的 `MultiplicationBudget/general-degree`。

- `COST-STABILITY.md` 原文 SHA-256 为 `8d5e67e854285f30107ada2832ae5d915e541b8912afba5e3f17493a9d151558`。

## 原稿与 Lean 结论

`CostFlatness.Test` 同时要求非空行集、K 至少为 1、A 可测且几乎处处包含总场的非零集，以及原稿的归一化余量不超过 1。另显式要求 A 上方差项可积。若其非负积分发散，则原稿的有限余量条件不可能满足。该条件防止实值积分对发散函数取默认零。没有预设 A 有界、连通或测度有限。

`flatness` 对应式 (2)–(4)、(6)、(9)。检查总场、全部旧行与此前的费用均取同一子序列。结论包含 A 测度有限且至多 3N/K、松弛量加 N 加方差的上界、能量上界 3NK，及对所有 [0,1] 权重的邻域估计。令 u 为归一化余量的平方根，末段参数之和至多 128Nu，邻域加权和至多 792NKu，按时间顺序的绝对偏差积分总和至多 3181NKu。

外部测试从同一个余量不等式推出归一化余量至少为 1/K。未把输运或一般预算第二项算入本包。

## 独立核验

私有目录 `~/mf25-4371/bmbudgetBlind.Is6a78Hw/CostFlatnessRepro`。Lean 4.37.1 `6be762c4573d467cf3159beda61a8e74cc269a36`，mathlib `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`。新建空构建目录，复用经独立清洁重建及逐项重放的上游共 230 个模块，按来源分为LocalFlags（19）、Pools（180）、ProjectiveSections（19）、StableProfiles（12）。核对导入闭包、源文件、编译产物和各自的复验记录。核心源摘要 `987529b58cb5ff4d43152c9d2b4f3c43e099f4c5927b617cccd55462bdc6961c`。

重新编译本包 13 个模块，全部通过 `--trust=0 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false` 和逐模块 `leanchecker -v`。逐个核对 `#print axioms`、直接依赖与声明位置，共 120 个互异常量，含 95 个定理常量，其中源码具名证明 65 个。110 项使用 Classical.choice、Quot.sound、propext、2 项使用 Quot.sound、propext、8 项使用 propext。重算的 `AUDIT.json` 与 `DECLARATIONS.tsv` 和形式化工作树逐字节一致。

在保留源与独立上游的私有副本中，从空的 `checked` 开始可按以下命令复核。全量重建上游用[包内命令](../CostFlatness/README.zh.md)。

```bash
export LEAN_NUM_THREADS=1
python3 -IB ../chain.py verify CostFlatness >build.log 2>&1
python3 -IB ../chain.py seal CostFlatness
python3 -IB cross.py
python3 -IB ../prove.py >outside.log 2>&1
```

## 外部引用测试

以下独立下游模块也已通过相同选项的编译、公理检查和单独重放。

```lean
module
public import CostFlatness.Main

open MultiplicationBudget StableProfiles CostFlatness MeasureTheory
public section
namespace Outside

theorem scale_floor {P : Sample} {A : Set ℝ} {K : ℝ} (h : Test P A K) :
    1/K ≤ sigma P A K := by
  rw [sigma,div_le_div_iff₀ h.k_pos h.denom]
  have nn : 0 ≤ ∫ t in A, (P.field t-K)^2 := integral_nonneg fun t => sq_nonneg _
  have floor : P.N ≤ residual P A K :=
    by linarith only [P.slackSum_nonneg,nn,(flatness h).2.2.1]
  rw [one_mul]
  exact mul_le_mul_of_nonneg_right floor h.k_pos.le

end Outside
```

## 复核摘要

前两项按键排序的紧凑 JSON 取摘要。

|对象|SHA-256|
|---|---|
|本包 Lean 源及 check.py 的文件名到摘要映射|`716d3c07ff0d70c915e19466af0d7e8cf0e357c608f072ff05ca675ad561bfbe`|
|上游模块名到源码摘要映射|`32a9575b9be86f1faeb2690bba5ab4221d310999a9b4595d395444a1bfca7a96`|
|`CostFlatness/AUDIT.json`|`a718461689070fac2897980efdf4df65ac0c26b800e3d36c5191680e54ce1845`|
|`CostFlatness/DECLARATIONS.tsv`|`b69ead4f5ab7d9e327fb16fdb97279ded72017448a3069c3fc743f6a029988e4`|
|`records.json`|`7e77909541c99d651eb583eecf6fefa5478d1fd76077ffedfb18dcb266e06b46`|
|`GRAPH.json`|`29460e1243e7471004dd8a454f2075081b23b545188580c1cdc59a5a3d4684e6`|
|`PROVENANCE.json`|`9988409388276274034b6c5943a52b0689e947075d649919f5980ae6d4841fd7`|
|`ARTIFACTS.json`|`33791af215f3961c36c02b44a4bdf9b15d4406594e8b94658fe7e40021d23b21`|
|`SEALED.json`|`f1c91e0838f3fcbcceb8535d5fa88b6856510dc53aecb374700cdc4652a5b17b`|
|`../chain.py`|`47884577532506ed955647879151a852f57f9a19b63d540ad8064905a6670b4c`|
|`cross.py`|`c3f11617a4a50d0e3b580a51579b62568120a2beb520c4afc7a3310eb9877119`|
|`../prove.py`|`07fb983b825a0cd379eaf30483419e6f40ab297d1393b49dbb5daa8635291685`|
|`Outside.lean`|`4f5cda4310b448a5478b970f473dee257ac58bb41e7dc46e8a169a142769739a`|
|`outside.log`|`bdcbf4ae4c4fa9f70f36bc41bafaa61625e5a442588baa739d7c9dc7d8f68bec`|
