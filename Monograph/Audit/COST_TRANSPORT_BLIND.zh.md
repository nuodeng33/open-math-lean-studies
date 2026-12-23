# 第五章经验费用与均匀分布的输运的独立重建

**第四关通过，范围限于下列声明。** 核对研究提交 `084c682fdabdd61b3dacb44b6bfecb195a22f322` 的 `MultiplicationBudget/general-degree`。

- `COST-STABILITY.md` 原文 SHA-256 为 `8d5e67e854285f30107ada2832ae5d915e541b8912afba5e3f17493a9d151558`。

## 原稿与 Lean 结论

`cost_stability` 对应稳定性主定理和式 (1)。经验分布为每个被选时刻各给质量 1/N，原子位置是费用除以 K。相同费用的各次出现分别计入。均匀分布由 [0,2] 上的 Lebesgue 测度除以 2 得到。输入仍为 `CostFlatness.Test`，包含支撑与余量的条件。

`Coupling` 要求概率测度、两个投影边缘和绝对位移可积。`wassersteinOne` 是真实耦合成本集合的下确界。检查到 `plan` 给出一个具体耦合及费用界，排除了空集取下确界的退化。距离上界为 3187 倍归一化余量平方根，任意序凸集的比例误差至多 226 倍该余量四次方根，同一个样本可供全部区间使用。

外部测试取单点区间，测度项为零。因此每个原子的相对重数也受同一误差约束，包含位于端点的原子。该结果不含正文示例中极限序列的具体选择。

## 独立核验

私有目录 `~/mf25-4371/bmbudgetBlind.Is6a78Hw/CostTransportRepro`。Lean 4.37.1 `6be762c4573d467cf3159beda61a8e74cc269a36`，mathlib `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`。新建空构建目录，复用经独立清洁重建及逐项重放的上游共 242 个模块，按来源分为CostFlatness（12）、LocalFlags（19）、Pools（180）、ProjectiveSections（19）、StableProfiles（12）。核对导入闭包、源文件、编译产物和各自的复验记录。核心源摘要 `987529b58cb5ff4d43152c9d2b4f3c43e099f4c5927b617cccd55462bdc6961c`。

重新编译本包 14 个模块，全部通过 `--trust=0 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false` 和逐模块 `leanchecker -v`。逐个核对 `#print axioms`、直接依赖与声明位置，共 125 个互异常量，含 101 个定理常量，其中源码具名证明 61 个。107 项使用 Classical.choice、Quot.sound、propext、3 项使用 Quot.sound、propext、15 项使用 propext。重算的 `AUDIT.json` 与 `DECLARATIONS.tsv` 和形式化工作树逐字节一致。

在保留源与独立上游的私有副本中，从空的 `checked` 开始可按以下命令复核。全量重建上游用[包内命令](../CostTransport/README.zh.md)。

```bash
export LEAN_NUM_THREADS=1
python3 -IB ../chain.py verify CostTransport >build.log 2>&1
python3 -IB ../chain.py seal CostTransport
python3 -IB cross.py
python3 -IB ../prove.py >outside.log 2>&1
```

## 外部引用测试

以下独立下游模块也已通过相同选项的编译、公理检查和单独重放。

```lean
module
public import CostTransport.Main

open MultiplicationBudget StableProfiles CostFlatness CostTransport MeasureTheory
open scoped Classical
public section
namespace Outside

theorem atom {P : Sample} {A : Set ℝ} {K : ℝ} (h : Test P A K) (a : ℝ) :
    ((P.s.filter fun i => P.c i/K = a).card:ℝ)/P.N ≤ 226*(sigma P A K)^(1/4:ℝ) := by
  have hu : volume.real ({a} ∩ Set.Icc (0:ℝ) 2) = 0 :=
    by simp [Measure.real,measure_mono_null Set.inter_subset_left (measure_singleton a)]
  have bound := CostTransport.interval h (J := {a}) Set.ordConnected_singleton
  rw [hu,zero_div,sub_zero] at bound
  exact (le_abs_self _).trans bound

end Outside
```

## 复核摘要

前两项按键排序的紧凑 JSON 取摘要。

|对象|SHA-256|
|---|---|
|本包 Lean 源及 check.py 的文件名到摘要映射|`22bbdcd78cb6d878fdaef88e058d64c3b3c69e470e993d3fc16691594ae21ae8`|
|上游模块名到源码摘要映射|`f16ee1409a8b127f4c910defe8e2fc1bbe686eada31ea2e5cd016c7b142741f1`|
|`CostTransport/AUDIT.json`|`e613dbf9a80aa03ef1e7291286fda3d8c76a29d7605bb28d4aed0f0bb4023686`|
|`CostTransport/DECLARATIONS.tsv`|`224ef95c486eba2bceff7b84ea314ca4328865f7ddd41b79d52181a5090a4603`|
|`records.json`|`4b52b37c496f42ca5659445f450994f004d7fc49ec185e780a109fa555558f04`|
|`GRAPH.json`|`9d5376320cab34a2d3afcf79b4c09b3a52c3cf9419772ddb4ca00a0902195229`|
|`PROVENANCE.json`|`554977175d601cad9d79c69984221dd930cbb695363a7a822a5a15f9f12cfa16`|
|`ARTIFACTS.json`|`f02491b14a548352e3c12a5526445286d602183f7a8e681d080c7d982dcfec8a`|
|`SEALED.json`|`a5374feebb8e958615903ddae7d25a2fddf078e54b9c036fbfd1a6ff7c7cc9e9`|
|`../chain.py`|`47884577532506ed955647879151a852f57f9a19b63d540ad8064905a6670b4c`|
|`cross.py`|`5a00f0508c73eb7c44ddf16087ae2ae428794dc4c774ccfeb455992d0296a0c2`|
|`../prove.py`|`07fb983b825a0cd379eaf30483419e6f40ab297d1393b49dbb5daa8635291685`|
|`Outside.lean`|`065a0c65f1c08ceded78c36f50806ff609aff98df529c15471b20e43f7dd5371`|
|`outside.log`|`ec93230967c1cebefd19f11bc8c6fbdfdb94657616ce76c97b06268a80b94ff4`|
