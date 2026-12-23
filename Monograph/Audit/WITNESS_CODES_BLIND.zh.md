# 第五章证书并界与同时和集下界的独立重建

**第四关通过，范围限于下列声明。** 核对研究提交 `084c682fdabdd61b3dacb44b6bfecb195a22f322` 的 `MultiplicationBudget/general-degree`。

- `SUMSET-WITNESSES.md` 原文 SHA-256 为 `c21c68c387724652669cb3252b5b2510b77cd66be12dd7256e08777d308b0c1f`。

## 原稿与 Lean 结论

对照 SUMSET-WITNESSES 第 1、3、4 节。`locate_all` 在看见终值前就固定至多 4^(h²) 个边形状。每次出现的证书可按同一置换重排边与有序端点。端点的值不同，因此回选至终端下标保持单射。构造不枚举 D，也不要求整数取值有界。`forced_pattern` 从边形状取至多 h 条边，各其余差值由两组不相交的已暴露边给出带符号和。

`Hypothesis` 保留成功事件与指定等式的联合测度上界，暴露集合可以任取，要求误差指数为 h²s 的小 o。它未从条件于成功的分布推导这一估计。`uniform` 要求 h、s 均发散，h 至多为 t 的某个固定幂，并有固定 β>0 使 2t≤(1−β)hs 最终成立。`simultaneous` 取 h 为 t 的上整，s 只需趋于无穷。对每组固定指数 k、l，失败事件已对任意两组等势整数集合和重数参数取并，门槛为 |A|≥n/t^k、M≤t^l。成功而违反 |A|²≤17|A+D| 的测度趋零。

`specialize` 允许再交一个联合测度有正下界的事件。外部测试在标准尺度上取该事件为全集。此包未单独建立原始实验所需的联合测度界。

## 独立核验

私有目录 `~/mf25-4371/bmbudgetBlind.Is6a78Hw/WitnessCodesRepro`。Lean 4.37.1 `6be762c4573d467cf3159beda61a8e74cc269a36`，mathlib `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`。新建空构建目录，复用经独立清洁重建及逐项重放的上游共 195 个模块，按来源分为Pools（181）、WitnessRows（6）、WitnessSampling（8）。核对导入闭包、源文件、编译产物和各自的复验记录。核心源摘要 `987529b58cb5ff4d43152c9d2b4f3c43e099f4c5927b617cccd55462bdc6961c`。

重新编译本包 14 个模块，全部通过 `--trust=0 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false` 和逐模块 `leanchecker -v`。逐个核对 `#print axioms`、直接依赖与声明位置，共 70 个互异常量，含 54 个定理常量，其中源码具名证明 40 个。6 项使用 零项公理、60 项使用 Classical.choice、Quot.sound、propext、1 项使用 Quot.sound、propext、3 项使用 propext。重算的 `AUDIT.json` 与 `DECLARATIONS.tsv` 和形式化工作树逐字节一致。

在保留源与独立上游的私有副本中，从空的 `checked` 开始可按以下命令复核。全量重建上游用[包内命令](../WitnessCodes/README.zh.md)。

```bash
export LEAN_NUM_THREADS=1
python3 -IB ../chain.py verify WitnessCodes >build.log 2>&1
python3 -IB ../chain.py seal WitnessCodes
python3 -IB cross.py
python3 -IB ../prove.py >outside.log 2>&1
```

## 外部引用测试

以下独立下游模块也已通过相同选项的编译、公理检查和单独重放。

```lean
module
public import WitnessCodes.Main

open MultiplicationBudget WitnessRows WitnessCodes SecondTerm MeasureTheory Filter
open scoped Pointwise
public section
namespace Outside

theorem choose_success {Ω ι : ℕ → Type} [∀ n, MeasurableSpace (Ω n)] [∀ n, Fintype (ι n)]
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsFiniteMeasure (μ n)]
    {G : ∀ n, Set (Ω n)} {Y : ∀ n, Ω n → ι n → ℤ} {s e : ℕ → ℝ}
    {δ : ℝ} (pos : 0 < δ) (hs : Tendsto s atTop atTop)
    (prob : Hypothesis μ G Y (fun n => ⌈T n⌉₊) s e)
    (live : ∀ᶠ n in atTop, δ ≤ (μ n).real (G n)) (k l : ℕ) :
    ∀ᶠ n in atTop, ∃ ω ∈ G n, AllSums n k l (Y n ω) := by
  simpa using specialize prob (standard hs) pos (E := fun _ => Set.univ)
    (by simpa using live) k l

end Outside
```

## 复核摘要

前两项按键排序的紧凑 JSON 取摘要。

|对象|SHA-256|
|---|---|
|本包 Lean 源及 check.py 的文件名到摘要映射|`7116d0049c0cf68aff1b06af63e7ab6ce36e533977f930f6201db5f8958d9421`|
|上游模块名到源码摘要映射|`2899d0123fb994e78b665f39be2fc32f21c4073a79f67b96403c3717d7202890`|
|`WitnessCodes/AUDIT.json`|`8a8a2673a6e605a6fe513d1f7854ac50c219ea309761de0e185b233a01ce05a1`|
|`WitnessCodes/DECLARATIONS.tsv`|`d7cb6c2e485b00463ab47d6ba2d669e6e1539e288a5f3e8c7729dfe4866380c1`|
|`records.json`|`541c6f3ae1849d026cd3fdb7dc23176d768e22909e7d1dfd67017e660fbfcbee`|
|`GRAPH.json`|`1199c6e232eb98244a6bd7fda3004296e9bf8ccc6d53f4a37fc4f49162dae18e`|
|`PROVENANCE.json`|`505b2e9c791119cfb7728fb5917b89ca82e0c7db1c9d49129ea862776f6837fb`|
|`ARTIFACTS.json`|`be9cabcbae62fbfdae7d5739b84a9ae5a1107a34513e13753777f578f649c2cf`|
|`SEALED.json`|`90b37d18e8926ba28b42c215ebd1bf8e5b6cb37886d83b749d58f8a7617bbd22`|
|`../chain.py`|`47884577532506ed955647879151a852f57f9a19b63d540ad8064905a6670b4c`|
|`cross.py`|`d1c9680e2e59dc7f4da4d2cda0082ae25c997f71a80db82b49bc3c328928b190`|
|`../prove.py`|`07fb983b825a0cd379eaf30483419e6f40ab297d1393b49dbb5daa8635291685`|
|`Outside.lean`|`ff7f5947ce9b44d1fc56ce37551a6db4c8919356f7c4617a5b0245e424e260d8`|
|`outside.log`|`6f0afd49b74925a7da5e668fad2eea6f9b4b0aa4e902be5e4f6e8139fb959c7e`|
