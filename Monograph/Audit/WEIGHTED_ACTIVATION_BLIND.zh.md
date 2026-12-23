# 第五章加权活化与频率积分的独立重建

**第四关通过，范围限于下列声明。** 核对研究提交 `084c682fdabdd61b3dacb44b6bfecb195a22f322` 的 `MultiplicationBudget/general-degree`。

- `WEIGHTED-FOURIER.md` 原文 SHA-256 为 `0d76623f5ff1d8ce1d52106e2f11c69ba779eed95a643867407a6763f6855a4c`。

## 原稿与 Lean 结论

核对 WEIGHTED-FOURIER 第 3 节。取非负费率 rₖ，独立关闭概率为 exp(−rₖ)。`ticket` 按恰好激活的子集相乘，`total` 在整个幂集上求和恰为一。`price` 为 2 的负覆盖数次幂对该分布的期望。检查空集、零费率及覆盖重叠均由同一公式处理。外部测试给出总价至多 1。

`Paid` 假设每个频率 x 的代表中心 c(x) 与候选中心 q 距离至多 1/128 时，f(x) 不超过所有坏桶费率之和的负指数。另需代表中心在闭单位圆盘内、各桶大小与权重满足 `Aligned`，以及频带上可积。将实部与虚部各离散成 513 个点，网格至多 2²⁰ 个。`integral_bound` 在 M>0 时给出频带积分上界 2²⁰·price/M。

覆盖数沿用每桶三个单位区间，原稿中长度 19 的覆盖、具体傅里叶积满足 Paid 的验证及对价的最终估计均不在本包独立结论之内。

## 独立核验

私有目录 `~/mf25-4371/bmbudgetBlind.Is6a78Hw/WeightedActivationRepro`。Lean 4.37.1 `6be762c4573d467cf3159beda61a8e74cc269a36`，mathlib `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`。新建空构建目录，复用经独立清洁重建及逐项重放的上游共 7 个模块，按来源分为FrequencyPacking（7）。核对导入闭包、源文件、编译产物和各自的复验记录。核心源摘要 `987529b58cb5ff4d43152c9d2b4f3c43e099f4c5927b617cccd55462bdc6961c`。

重新编译本包 5 个模块，全部通过 `--trust=0 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false` 和逐模块 `leanchecker -v`。逐个核对 `#print axioms`、直接依赖与声明位置，共 29 个互异常量，含 21 个定理常量，其中源码具名证明 15 个。27 项使用 Classical.choice、Quot.sound、propext、2 项使用 propext。重算的 `AUDIT.json` 与 `DECLARATIONS.tsv` 和形式化工作树逐字节一致。

在保留源与独立上游的私有副本中，从空的 `checked` 开始可按以下命令复核。全量重建上游用[包内命令](../WeightedActivation/README.zh.md)。

```bash
export LEAN_NUM_THREADS=1
python3 -IB ../chain.py verify WeightedActivation >build.log 2>&1
python3 -IB ../chain.py seal WeightedActivation
python3 -IB cross.py
python3 -IB ../prove.py >outside.log 2>&1
```

## 外部引用测试

以下独立下游模块也已通过相同选项的编译、公理检查和单独重放。

```lean
module
public import WeightedActivation.Main

open MultiplicationBudget WeightedActivation FrequencyPacking Finset
public section
namespace Outside

theorem maximum_price {U : Finset ℕ} {r : ℕ → ℝ}
    (pos : ∀ k ∈ U, 0 ≤ r k) : price r U ≤ 1 := by
  apply le_trans _ (total r U).le
  exact sum_le_sum fun V hV => mul_le_of_le_one_right
    (ticket_nonneg pos (mem_powerset.mp hV))
    (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num)))

end Outside
```

## 复核摘要

前两项按键排序的紧凑 JSON 取摘要。

|对象|SHA-256|
|---|---|
|本包 Lean 源及 check.py 的文件名到摘要映射|`db12875d4a495f0419b5d00c1a9ad8305c411d60452e89e66af537a696465854`|
|上游模块名到源码摘要映射|`55c5cddae6dc23ab557badaa15902b6d3cbc872ac9a6620c639ff4fc8cb8ad75`|
|`WeightedActivation/AUDIT.json`|`0dd21908a3bb81aa118f89f11cf89341b0388f14464f2398a87fe15e59b415d0`|
|`WeightedActivation/DECLARATIONS.tsv`|`5e768d53f36fa317dcf8748f4cd2677382cd23365a4234e84fc3d24b2cf3bd8d`|
|`records.json`|`843c910d657fa1cd50ccff22a35ca22614f1908afae82ecdd85a2af7a5acea4e`|
|`GRAPH.json`|`85c50dfd77c0dd1bfad8a04cba36f5d31d52b748ea2054e7c6c9456e7840405e`|
|`PROVENANCE.json`|`c5172484350f7fa67b931c8d350baf94a61fe12c896e6ffb58f94e286af81898`|
|`ARTIFACTS.json`|`ddd12fca475552b2fadda5add550d75b5d87456051bb46257baf082a74b090b8`|
|`SEALED.json`|`b2f15d4c6870b6b6795971b002270311ba88f62f664be6cc96b22ac6d5f26443`|
|`../chain.py`|`47884577532506ed955647879151a852f57f9a19b63d540ad8064905a6670b4c`|
|`cross.py`|`480bbc5af5255637484234f80278e5193c0ce2001fd19d97c6db04f63c14dbca`|
|`../prove.py`|`07fb983b825a0cd379eaf30483419e6f40ab297d1393b49dbb5daa8635291685`|
|`Outside.lean`|`63746bf85197c6a9616c01cec69e3b0a57fe8dcb70bb9977db2d122879938ee7`|
|`outside.log`|`ac1e3dbc215899c9e4ca21013b907daf038f87a93a08ec05a09ae7845252f0f3`|
