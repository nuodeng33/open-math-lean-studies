# 第五章共享第一源与整数和的化归的独立重建

**第四关通过，范围限于下列声明。** 核对研究提交 `084c682fdabdd61b3dacb44b6bfecb195a22f322` 的 `MultiplicationBudget/general-degree`。

- `WEIGHTED-FOURIER.md` 原文 SHA-256 为 `0d76623f5ff1d8ce1d52106e2f11c69ba779eed95a643867407a6763f6855a4c`。

## 原稿与 Lean 结论

对照 WEIGHTED-FOURIER 第 1 节。各源为非空且两两不交的有限自然数集合，固定 j 属于指标集。每个原始特征函数与第 j 个取算术平均，乘积保留任意满足下界的实指数。规模要求 t≥4、K>0、总基数 P≥tK/2、各 L 至少为 2 及各 |Pᵢ|≤2LᵢK。`geometric_ratio` 单独从首源下界和长度总和至多 3Lⱼ 得 P≤12|Pⱼ|。

`reduce` 选统一抽样次数为 ⌈64t⌉，各残余项重复数为 ⌈2⁴⁰(|Pᵢ|/K)log₂ Lᵢ⌉。它构造某个非空有限类型上的整数值函数 y，其特征函数本身及模分别与残余积匹配。`Groups.copy` 用首源保留的两个幂次控制误差。若均匀并集样本之和再加独立 y 的每个原子至多 b，则 T≤2t 时目标积分至多 b+12(t/P)·2^(−T)。

这是一条替代的中间化归。未强制残余分布等于原稿 λ 的固定卷积，也未由此单独取得原文式 (1)。外部测试从首源占比推出 |Pⱼ|≥tK/24。

## 独立核验

私有目录 `~/mf25-4371/bmbudgetBlind.Is6a78Hw/FourierSharingRepro`。Lean 4.37.1 `6be762c4573d467cf3159beda61a8e74cc269a36`，mathlib `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`。新建空构建目录，复用经独立清洁重建及逐项重放的上游共 15 个模块，按来源分为DiscreteFourier（8）、FrequencyPacking（7）。核对导入闭包、源文件、编译产物和各自的复验记录。核心源摘要 `987529b58cb5ff4d43152c9d2b4f3c43e099f4c5927b617cccd55462bdc6961c`。

重新编译本包 11 个模块，全部通过 `--trust=0 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false` 和逐模块 `leanchecker -v`。逐个核对 `#print axioms`、直接依赖与声明位置，共 100 个互异常量，含 73 个定理常量，其中源码具名证明 38 个。2 项使用 零项公理、84 项使用 Classical.choice、Quot.sound、propext、4 项使用 Quot.sound、propext、10 项使用 propext。重算的 `AUDIT.json` 与 `DECLARATIONS.tsv` 和形式化工作树逐字节一致。

在保留源与独立上游的私有副本中，从空的 `checked` 开始可按以下命令复核。全量重建上游用[包内命令](../FourierSharing/README.zh.md)。

```bash
export LEAN_NUM_THREADS=1
python3 -IB ../chain.py verify FourierSharing >build.log 2>&1
python3 -IB ../chain.py seal FourierSharing
python3 -IB cross.py
python3 -IB ../prove.py >outside.log 2>&1
```

## 外部引用测试

以下独立下游模块也已通过相同选项的编译、公理检查和单独重放。

```lean
module
public import FourierSharing.Main

open MultiplicationBudget FourierSharing
public section
namespace Outside

theorem first_large {ι : Type} {U : Finset ι} {P : ι → Finset ℕ} {j : ι}
    {K t : ℝ} {L : ι → ℝ} (data : Groups U P j) (scale : Scale U P L K t)
    (base : L j*K/2 ≤ (P j).card) (decay : (∑ i ∈ U, L i) ≤ 3*L j) :
    t*K ≤ 24*((P j).card : ℝ) := by
  have ratio : ((allP U P).card : ℝ) ≤ 12*((P j).card:ℝ) :=
    by exact_mod_cast geometric_ratio data scale base decay
  linarith only [ratio,scale.total]

end Outside
```

## 复核摘要

前两项按键排序的紧凑 JSON 取摘要。

|对象|SHA-256|
|---|---|
|本包 Lean 源及 check.py 的文件名到摘要映射|`a72f0e0cef3bf6eec6f65eef93887277309d1e02652583499bc9a27305680652`|
|上游模块名到源码摘要映射|`5184f0e6b0648478e9ef4b914d03a6a53e24e12357cd1c597f1488ed8fec64f5`|
|`FourierSharing/AUDIT.json`|`f79e3894b3b4715d1bcac4d3803d32dc4f9f97a75bbd45303c4df796c0e3b06e`|
|`FourierSharing/DECLARATIONS.tsv`|`1b59315a16dda8f42ea277e0fba63e12ff46f2b25f9aec0081613502973a73cd`|
|`records.json`|`e8568225f6b0561f76366faec48c18cd519cb59d6fb692e9b216804a7d593d98`|
|`GRAPH.json`|`3a7387ba034dccf33d310887c653f7ad9f715fcc129f180f82084d1e29fcf197`|
|`PROVENANCE.json`|`13691881c79211fc8dbe2babacee507d9ef0039fa0434ed2cf863d464f6e9bca`|
|`ARTIFACTS.json`|`531288b40cb5009c3d06e541baa016ab5b085074a91a29c4347fb2db01f1e73b`|
|`SEALED.json`|`b7f355f3f9667ddf18a56c610c4eafb728b46c8d061e0527727ecc4a12f6eb17`|
|`../chain.py`|`47884577532506ed955647879151a852f57f9a19b63d540ad8064905a6670b4c`|
|`cross.py`|`0443ec1459715aea4f73e5a3f9fa751c0893ce65982fcba5bd24d39fd63a8043`|
|`../prove.py`|`07fb983b825a0cd379eaf30483419e6f40ab297d1393b49dbb5daa8635291685`|
|`Outside.lean`|`8863c987b590e479870b94fc1f44060ef12c1ba045792c3e59b1e7813663d7b9`|
|`outside.log`|`f5f1bf29a17998e5c0b844a52c66d6691822778fda8a324f6701abdc23d6d40a`|
