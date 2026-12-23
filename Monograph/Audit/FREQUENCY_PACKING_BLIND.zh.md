# 第五章加权多数与频率排斥的独立重建

**第四关通过，范围限于下列声明。** 核对研究提交 `084c682fdabdd61b3dacb44b6bfecb195a22f322` 的 `MultiplicationBudget/general-degree`。

- `WEIGHTED-FOURIER.md` 原文 SHA-256 为 `0d76623f5ff1d8ce1d52106e2f11c69ba779eed95a643867407a6763f6855a4c`。
- `PIVOT-CONCENTRATION.md` 原文 SHA-256 为 `0c4b01fd047d881cc9ccd4e89a478867204bd3acda2ad0f5a7e336d77f6a07f7`。

## 原稿与 Lean 结论

对照 WEIGHTED-FOURIER 第 3 节与 PIVOT-CONCENTRATION 第 3 节。`Aligned` 要求选中桶内每个整数 z 在 [2^k M,2^(k+1) M) 并有非负权重，`simultaneous` 另取 M>0。好桶要求某个子集的权重严格超过全桶的一半，每一点的复相位距同一中心不超过 1/32。故两频率在同一桶好时必有共同点。零总权重不会虚假通过。好频率组是闭集。

`cells k` 为三个指标 k、k+1、k+2。对每个被覆盖的指标，`cell_exclusion` 给出相邻二进尺度之间的差值排斥。`simultaneous` 在 |ξ|≤1/(4M) 上把测度界压到 1/M 再乘 2 的负覆盖基数次幂，重叠指标只计一次。空桶族的覆盖数为零。外部测试将单桶界化为 1/(8M)。

原稿另用以圈数计的 2⁻²⁴ 半径和长度 19 的区间。这里只核验三个单位区间和复平面距离版本，未把原稿长度 19 的中间估计计为已形式化。最终指数能否由这个版本取得要另接桶费用估计。

## 独立核验

私有目录 `~/mf25-4371/bmbudgetBlind.Is6a78Hw/FrequencyPackingRepro`。Lean 4.37.1 `6be762c4573d467cf3159beda61a8e74cc269a36`，mathlib `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`。新建空构建目录，本包没有需复用的其他专著包模块。核对导入闭包、源文件、编译产物和各自的复验记录。核心源摘要 `987529b58cb5ff4d43152c9d2b4f3c43e099f4c5927b617cccd55462bdc6961c`。

重新编译本包 8 个模块，全部通过 `--trust=0 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false` 和逐模块 `leanchecker -v`。逐个核对 `#print axioms`、直接依赖与声明位置，共 74 个互异常量，含 62 个定理常量，其中源码具名证明 33 个。1 项使用 零项公理、60 项使用 Classical.choice、Quot.sound、propext、2 项使用 Quot.sound、propext、11 项使用 propext。重算的 `AUDIT.json` 与 `DECLARATIONS.tsv` 和形式化工作树逐字节一致。

在保留源与独立上游的私有副本中，从空的 `checked` 开始可按以下命令复核。全量重建上游用[包内命令](../FrequencyPacking/README.zh.md)。

```bash
export LEAN_NUM_THREADS=1
python3 -IB ../chain.py verify FrequencyPacking >build.log 2>&1
python3 -IB ../chain.py seal FrequencyPacking
python3 -IB cross.py
python3 -IB ../prove.py >outside.log 2>&1
```

## 外部引用测试

以下独立下游模块也已通过相同选项的编译、公理检查和单独重放。

```lean
module
public import FrequencyPacking.Main

open MultiplicationBudget FrequencyPacking MeasureTheory
public section
namespace Outside

theorem single_bucket {M : ℝ} (pos : 0 < M) {w : ℕ → ℝ} {b : ℕ → Finset ℕ}
    (k : ℕ) (ok : Aligned M w b {k}) (q : ℂ) :
    volume.real (band M ∩ group w b q {k}) ≤ (1/M)/8 := by
  have h := simultaneous pos ok q
  norm_num [cover,cells_card] at h ⊢
  exact h

end Outside
```

## 复核摘要

前两项按键排序的紧凑 JSON 取摘要。

|对象|SHA-256|
|---|---|
|本包 Lean 源及 check.py 的文件名到摘要映射|`a302e48740795aa570a26f680bce5861cd7e2b39167ed0acaeb9b9784592c5b4`|
|上游模块名到源码摘要映射|`44136fa355b3678a1146ad16f7e8649e94fb4fc21fe77e8310c060f61caaff8a`|
|`FrequencyPacking/AUDIT.json`|`a23385abfedd6b926a345766c70c718261002199d8c00530b628c3ed23b5080c`|
|`FrequencyPacking/DECLARATIONS.tsv`|`983bd156ba09468479da271c8153298e5948586c2e24f717aecbdcb1b27ada0f`|
|`records.json`|`55b3398b12e6851aa0b02b5e3b2d457aa2fc6998290f187ba16d775639abef17`|
|`GRAPH.json`|`687c21bfc16b25f97498123e2acbfbe47ed534dac6a16ac6e9501eeb7a7d851b`|
|`PROVENANCE.json`|`ca3d163bab055381827226140568f3bef7eaac187cebd76878e0b63e9e442356`|
|`ARTIFACTS.json`|`74bd55dfd0263720dc8fed9d7f08b75400cc24fcd761652537bbd7f983f3107c`|
|`SEALED.json`|`e042bbbb6e5d00b39f0cf65e2379cfe445725fba951bbec392f5281ff1cce9d3`|
|`../chain.py`|`47884577532506ed955647879151a852f57f9a19b63d540ad8064905a6670b4c`|
|`cross.py`|`5bcebea33211b4943e318aff34107606cc9fee8bbed17bb8f2ff128e6901b087`|
|`../prove.py`|`07fb983b825a0cd379eaf30483419e6f40ab297d1393b49dbb5daa8635291685`|
|`Outside.lean`|`96708e5916a96b4dbdc08590685150833bd8cae13408a274a134f8ee2f1b5087`|
|`outside.log`|`3f280cc925d6d7ecc320d256adf51fbc736d880951e444c01e51e0130594e2c3`|
