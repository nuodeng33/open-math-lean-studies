# 第五章最小样本与卷积原子的独立重建

**第四关通过，范围限于下列声明。** 核对研究提交 `084c682fdabdd61b3dacb44b6bfecb195a22f322` 的 `MultiplicationBudget/general-degree`。

- `WEIGHTED-FOURIER.md` 原文 SHA-256 为 `0d76623f5ff1d8ce1d52106e2f11c69ba779eed95a643867407a6763f6855a4c`。

## 原稿与 Lean 结论

核对 WEIGHTED-FOURIER 第 2 节。原稿分块后留一次样本，Lean 用全部可能的最小位置作并界。其余 q−1 项固定后，独立剩余和必须进入以目标值减去这些项为中心、以其最小值为半径的区间。由于 x 在非空有限类型上单射，每个剩余和至多用一个 x 的下标补足。相同最小值可占多个位置，并界仍有效。

`prior x z` 计严格小于 z 的下标数。区间上界 `payment` 为 2²⁵·2^(−T+8t(prior+1)/|A|)。当 2t≤|A| 时多付的一格至多为因子 16。`minimum_cost` 以其余样本数至少 16t 控制指数权的期望至多 2。`integrate_minimum` 在 t≥4、64t≤q≤65t 下给每个整数原子上界 2³⁷(t/|A|)·2^(−T)。独立 y 的区间上界仍须另证。

外部测试在 2³⁸t·2^(−T)<|A| 时把结论转成每个原子严格小于 1/2。

## 独立核验

私有目录 `~/mf25-4371/bmbudgetBlind.Is6a78Hw/MinimumSampleRepro`。Lean 4.37.1 `6be762c4573d467cf3159beda61a8e74cc269a36`，mathlib `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`。新建空构建目录，复用经独立清洁重建及逐项重放的上游共 15 个模块，按来源分为DiscreteFourier（8）、FrequencyPacking（7）。核对导入闭包、源文件、编译产物和各自的复验记录。核心源摘要 `987529b58cb5ff4d43152c9d2b4f3c43e099f4c5927b617cccd55462bdc6961c`。

重新编译本包 8 个模块，全部通过 `--trust=0 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false` 和逐模块 `leanchecker -v`。逐个核对 `#print axioms`、直接依赖与声明位置，共 52 个互异常量，含 43 个定理常量，其中源码具名证明 20 个。1 项使用 零项公理、44 项使用 Classical.choice、Quot.sound、propext、7 项使用 propext。重算的 `AUDIT.json` 与 `DECLARATIONS.tsv` 和形式化工作树逐字节一致。

在保留源与独立上游的私有副本中，从空的 `checked` 开始可按以下命令复核。全量重建上游用[包内命令](../MinimumSample/README.zh.md)。

```bash
export LEAN_NUM_THREADS=1
python3 -IB ../chain.py verify MinimumSample >build.log 2>&1
python3 -IB ../chain.py seal MinimumSample
python3 -IB cross.py
python3 -IB ../prove.py >outside.log 2>&1
```

## 外部引用测试

以下独立下游模块也已通过相同选项的编译、公理检查和单独重放。

```lean
module
public import MinimumSample.Main

open MultiplicationBudget DiscreteFourier MinimumSample
public section
namespace Outside

theorem no_dominant_atom {A B : Type} [Fintype A] [Fintype B] [Nonempty A]
    {x : A → ℕ} {y : B → ℤ} {t T : ℝ} {q : ℕ} (inj : Function.Injective x)
    (ht : 4 ≤ t) (room : 2*t ≤ Fintype.card A) (large : 64*t ≤ q) (small : (q:ℝ) ≤ 65*t)
    (intervals : ∀ i a, mass y a (x i) ≤ payment T t x (x i))
    (save : 2^38*t*(2:ℝ)^(-T) < Fintype.card A) (a : ℤ) :
    atom (fun u : (Fin q → A) × B => samples (MinimumSample.cast x) q u.1 + y u.2) a < 1/2 := by
  apply (integrate_minimum inj ht room large small intervals a).trans_lt
  field_simp
  linarith only [save]

end Outside
```

## 复核摘要

前两项按键排序的紧凑 JSON 取摘要。

|对象|SHA-256|
|---|---|
|本包 Lean 源及 check.py 的文件名到摘要映射|`6242174f48934322d741f51d1ee8b7954bacd985b476f42298bb017be8122ad3`|
|上游模块名到源码摘要映射|`5184f0e6b0648478e9ef4b914d03a6a53e24e12357cd1c597f1488ed8fec64f5`|
|`MinimumSample/AUDIT.json`|`45ac2ec89bd8813c1ae6d471edd8bea3709d62b327de4e445158f1699180c312`|
|`MinimumSample/DECLARATIONS.tsv`|`70486eec481388731c580bbc6d14c929a8b0e3610de8bb14c277c7d130cf019f`|
|`records.json`|`4f58489d43a79d3c54bd5f3153b4a884ef4b3be0d417d11fb7984fd7cb48bb67`|
|`GRAPH.json`|`e92251e15dac48af0d6aa9d452d6ffb646c6b2c59296c462eba4351e5253b93d`|
|`PROVENANCE.json`|`13691881c79211fc8dbe2babacee507d9ef0039fa0434ed2cf863d464f6e9bca`|
|`ARTIFACTS.json`|`c880cb2604c815d2ef08096705f51b3a640bc627a4b8b79b6aba9e37069e73c6`|
|`SEALED.json`|`44d0cf57adb5a53b454d3468b0b352cc90c6f48591f964f17f82bf4e42cad7d0`|
|`../chain.py`|`47884577532506ed955647879151a852f57f9a19b63d540ad8064905a6670b4c`|
|`cross.py`|`b00d4b78e38e6ffed6fd5acfa4840672b8d2e160693610d65871b3ead7f4013d`|
|`../prove.py`|`07fb983b825a0cd379eaf30483419e6f40ab297d1393b49dbb5daa8635291685`|
|`Outside.lean`|`cd004132e9479cb7f474641510474448876ec1af144e961083453a6f58a9bacf`|
|`outside.log`|`da26b67decc1af685df7d74cfb8d033deb10d6d5e666deb0e36c160d4bd08498`|
