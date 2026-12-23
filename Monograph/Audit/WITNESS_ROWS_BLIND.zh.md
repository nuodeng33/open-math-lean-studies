# 第五章和集的双向轻中心见证的独立重建

**第四关通过，范围限于下列声明。** 核对研究提交 `084c682fdabdd61b3dacb44b6bfecb195a22f322` 的 `MultiplicationBudget/general-degree`。

- `SUMSET-WITNESSES.md` 原文 SHA-256 为 `c21c68c387724652669cb3252b5b2510b77cd66be12dd7256e08777d308b0c1f`。

## 原稿与 Lean 结论

核对 SUMSET-WITNESSES 第 2 节。`sparse` 对每个非零整数差限制有序 A 端点对的数量，负差包括在内。`natural` 把自然数枢轴的等差条件移至整数，避免截断减法。`extraction` 要求 A、D 基数同为 N，2NM≤R² 且 17|A+D|<N²，R 为可选整数阈值。

`many` 双向去重中心后得到严格超过 12N² 个有向四元组。两个 A 端点不同，两个 D 端点由非零差也可知不同。检查一次共享端点的其余候选时，直配确定和，交叉配确定差，因此必须同时限制正、负两族的重中心。固定一对 A 标签及一个 D 元素后，避让集不超过 4R，两个方向同时成立。

外部测试取出两组严格递增、具有相同正差的元素。此包不要求不同四元组彼此无公共 A 端点。跨见证互异性与证书计数由后续模块处理。

## 独立核验

私有目录 `~/mf25-4371/bmbudgetBlind.Is6a78Hw/WitnessRowsRepro`。Lean 4.37.1 `6be762c4573d467cf3159beda61a8e74cc269a36`，mathlib `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`。新建空构建目录，复用经独立清洁重建及逐项重放的上游共 181 个模块，按来源分为Pools（181）。核对导入闭包、源文件、编译产物和各自的复验记录。核心源摘要 `987529b58cb5ff4d43152c9d2b4f3c43e099f4c5927b617cccd55462bdc6961c`。

重新编译本包 7 个模块，全部通过 `--trust=0 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false` 和逐模块 `leanchecker -v`。逐个核对 `#print axioms`、直接依赖与声明位置，共 91 个互异常量，含 77 个定理常量，其中源码具名证明 27 个。7 项使用 零项公理、82 项使用 Classical.choice、Quot.sound、propext、1 项使用 Quot.sound、propext、1 项使用 propext。重算的 `AUDIT.json` 与 `DECLARATIONS.tsv` 和形式化工作树逐字节一致。

在保留源与独立上游的私有副本中，从空的 `checked` 开始可按以下命令复核。全量重建上游用[包内命令](../WitnessRows/README.zh.md)。

```bash
export LEAN_NUM_THREADS=1
python3 -IB ../chain.py verify WitnessRows >build.log 2>&1
python3 -IB ../chain.py seal WitnessRows
python3 -IB cross.py
python3 -IB ../prove.py >outside.log 2>&1
```

## 外部引用测试

以下独立下游模块也已通过相同选项的编译、公理检查和单独重放。

```lean
module
public import WitnessRows.Main

open MultiplicationBudget WitnessRows
open scoped Pointwise
public section
namespace Outside

theorem shared_difference {A D : Finset ℤ} {R M : ℕ}
    (eq : A.card = D.card) (mult : sparse A M) (light : 2*D.card*M ≤ R^2)
    (bad : 17*(A+D).card < D.card^2) :
    ∃ a ∈ A, ∃ b ∈ A, ∃ d ∈ D, ∃ e ∈ D, a < b ∧ d < e ∧ b-a=e-d := by
  obtain ⟨W,h,valid,_⟩ := extraction eq rfl mult light bad
  obtain ⟨w,hw⟩ := Finset.card_pos.mp (show 0 < W.card by omega)
  obtain ⟨ha,hb,hd,he,ne,t⟩ := valid w hw
  rcases lt_or_gt_of_ne ne with lt|gt
  · exact ⟨_,ha,_,hb,_,he,_,hd,lt,by omega,by omega⟩
  exact ⟨_,hb,_,ha,_,hd,_,he,gt,by omega,t⟩

end Outside
```

## 复核摘要

前两项按键排序的紧凑 JSON 取摘要。

|对象|SHA-256|
|---|---|
|本包 Lean 源及 check.py 的文件名到摘要映射|`4d17f51f51322b236aaf0dacc09b9137d2a5d102638ccca0d29c39b54934aa8e`|
|上游模块名到源码摘要映射|`eac904ee1b2308b87f6d11d5b0ac4023ddcf0eecf0cb307576ab71bbf741d793`|
|`WitnessRows/AUDIT.json`|`099d3b32450d5225c70d16e67e3c7a5af98a4bf3d0cd620ac4a60962975e758b`|
|`WitnessRows/DECLARATIONS.tsv`|`f24104067c742f267705d67ed2040c67c9cb3d2a1159bb4658f899ede1ba3290`|
|`records.json`|`4429f6bd612383530f7b34207cb6132e4581ba62b0cdc313f760ec27f161a20b`|
|`GRAPH.json`|`98cc725e9c8c5493eb67260f164d3a3f390d4a3cea4cf7a058f0e0d123b8a6e2`|
|`PROVENANCE.json`|`46dd1bd97b93eb815b9c35d06ecc4ca4be1705263ee4c1ec3037241ddebc3900`|
|`ARTIFACTS.json`|`89fc8aa6bf1ade53933767437024ced3176b7b02ab93dd92dba6eb14d3f312be`|
|`SEALED.json`|`9e03ba793bedfbf1fb823ab76d139f6105553b6e19b68333cf1c5bd24a2ef94a`|
|`../chain.py`|`47884577532506ed955647879151a852f57f9a19b63d540ad8064905a6670b4c`|
|`cross.py`|`59ce2be23685337306e604e137d5be1b26ac0967dedcbaafcf546a1eec18e5c4`|
|`../prove.py`|`07fb983b825a0cd379eaf30483419e6f40ab297d1393b49dbb5daa8635291685`|
|`Outside.lean`|`528337529df599210c1215442838006bd20016e71810017e63851b85a9895b1f`|
|`outside.log`|`5a7ea712e7349916941ea70439eca44ef0689f4660fc8943f5dfcdf2413f8574`|
