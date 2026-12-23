# 第五章普通门密度与未来偏差的独立重建

**第四关通过，范围限于下列声明。** 核对研究提交 `084c682fdabdd61b3dacb44b6bfecb195a22f322` 的 `MultiplicationBudget/general-degree`。

- `COST-STABILITY.md` 原文 SHA-256 为 `8d5e67e854285f30107ada2832ae5d915e541b8912afba5e3f17493a9d151558`。

## 原稿与 Lean 结论

`StableProfiles.of_ordinary` 对应原稿假设及第 1 节。选取的行集可跳过任意多个门，记录完整旧枢轴表。每行要求新枢轴 z 严格大于较大输入次数 a，之前的选中枢轴须在旧表内。费用上界对原来的全表选择取值。未要求新枢轴等于乘积次数。a 为零或 z 超过 2a 时宽度截为 1。

`Row.rim_price` 和 `Row.deviation_price` 分别向同一旧表计价，避免对成对抵消重复收取。末段长为 min(x,1−x)/32。核对每一窄行两旧项各自上界 1/2，宽行低伴项上界 h，另一项上界 1−h。`Sample.future` 将早行对晚行的偏差按晚行汇总，保留方向。

`Sample.estimates` 同时给出末段与总场的平方积分之和至多总费用加 2N，以及未来偏差总量至多总费用加 N 减总场平方积分再加两倍邻域加权和。此处无平坦度假设。该包提供第 1 至 3 节的有限估计，尚未单独推出输运距离。外部测试令所有末段长度为零，检验偏差项与场能量可直接合并。

## 独立核验

私有目录 `~/mf25-4371/bmbudgetBlind.Is6a78Hw/StableProfilesRepro`。Lean 4.37.1 `6be762c4573d467cf3159beda61a8e74cc269a36`，mathlib `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`。新建空构建目录，复用经独立清洁重建及逐项重放的上游共 218 个模块，按来源分为LocalFlags（19）、Pools（180）、ProjectiveSections（19）。核对导入闭包、源文件、编译产物和各自的复验记录。核心源摘要 `987529b58cb5ff4d43152c9d2b4f3c43e099f4c5927b617cccd55462bdc6961c`。

重新编译本包 13 个模块，全部通过 `--trust=0 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false` 和逐模块 `leanchecker -v`。逐个核对 `#print axioms`、直接依赖与声明位置，共 196 个互异常量，含 137 个定理常量，其中源码具名证明 96 个。18 项使用 零项公理、172 项使用 Classical.choice、Quot.sound、propext、6 项使用 propext。重算的 `AUDIT.json` 与 `DECLARATIONS.tsv` 和形式化工作树逐字节一致。

在保留源与独立上游的私有副本中，从空的 `checked` 开始可按以下命令复核。全量重建上游用[包内命令](../StableProfiles/README.zh.md)。

```bash
export LEAN_NUM_THREADS=1
python3 -IB ../chain.py verify StableProfiles >build.log 2>&1
python3 -IB ../chain.py seal StableProfiles
python3 -IB cross.py
python3 -IB ../prove.py >outside.log 2>&1
```

## 外部引用测试

以下独立下游模块也已通过相同选项的编译、公理检查和单独重放。

```lean
module
public import StableProfiles.Main

open MultiplicationBudget StableProfiles MeasureTheory
public section
namespace Outside

theorem future_budget (P : Sample) (hq : ∀ i ∈ P.s, (P.g i).h = 0) :
    (∫ t, P.field t^2) + (∑ i ∈ P.s, ∑ j ∈ P.post i, (P.g i).dev (P.g j))
      ≤ P.costSum + P.N := by
  have hz : ∑ i ∈ P.s, (P.g i).h*P.Q i = 0 :=
    Finset.sum_eq_zero fun i hi => by rw [hq i hi,zero_mul]
  linarith only [P.estimates.2,hz]

end Outside
```

## 复核摘要

前两项按键排序的紧凑 JSON 取摘要。

|对象|SHA-256|
|---|---|
|本包 Lean 源及 check.py 的文件名到摘要映射|`1fc6aff206c1f626a8db99808063bd52a5c0dfead097202c446317627a817d52`|
|上游模块名到源码摘要映射|`904b098472c237166fc049e4522b349a559a2f19e8141ecc5af60eea3dfe7d95`|
|`StableProfiles/AUDIT.json`|`e5ef36c21213253ac7d6c1ea417fd80335bc8f444b0346fd8dabe68114117d04`|
|`StableProfiles/DECLARATIONS.tsv`|`358b02340c360a34399ca6fabed0987e76f7dbede8d52784569efa395d0ed39a`|
|`records.json`|`7ddfa675c18d99e92b719427d749c855e0e716561aa19e38bb21a4981f121a9c`|
|`GRAPH.json`|`2a1b3fec2d0d3fe6c0f038e398669609c01c8b2c8215df2260e308ac5a7324ca`|
|`PROVENANCE.json`|`cb88ec30a5e39eb5521217d522343b503509329dc2d235eed6b0497d52b85ec1`|
|`ARTIFACTS.json`|`c1e3f9bc6e217fbffffb0afc7dac55ec02cbeb2563d49bd59adb90902f5bf2a2`|
|`SEALED.json`|`592ab52f4fa7f436dd4429eb61718486a0f24fbcac1b7ba9c19500c4f9b8e318`|
|`../chain.py`|`47884577532506ed955647879151a852f57f9a19b63d540ad8064905a6670b4c`|
|`cross.py`|`4cb62945e63bac47a49b556f1ecabc91647f4c24896fb0216df03e30915e6cb3`|
|`../prove.py`|`07fb983b825a0cd379eaf30483419e6f40ab297d1393b49dbb5daa8635291685`|
|`Outside.lean`|`6616e74f3918c199e9fe62ecab38115442d463023a46b81b95f93cf47ed4ffed`|
|`outside.log`|`e911b7906badfd67db5dd3d5e36f0420c81f4b86820e991b0c8168e078ae98e9`|
