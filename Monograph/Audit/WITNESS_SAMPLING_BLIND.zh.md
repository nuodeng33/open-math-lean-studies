# 第五章抽样与互异端点提取的独立重建

**第四关通过，范围限于下列声明。** 核对研究提交 `084c682fdabdd61b3dacb44b6bfecb195a22f322` 的 `MultiplicationBudget/general-degree`。

- `SUMSET-WITNESSES.md` 原文 SHA-256 为 `c21c68c387724652669cb3252b5b2510b77cd66be12dd7256e08777d308b0c1f`。

## 原稿与 Lean 结论

对应 SUMSET-WITNESSES 第 2 节的确定性提取。Lean 采用从 D 有放回取 h 个值的槽位模型。不同槽位可重复取值，但每条被选边连接的值由非零差保证不同。`Certificate` 对同一个 g 要求在 Fin r × Bool 上单射，故 r 个有序对的全部 2r 个 A 端点互异。该结论足以供后续差值计数，未把槽位声明为 h 个互异的 D 元素。

`sample` 先在有限均匀抽取的全部函数上估计可保留的有向见证数，给出某次抽取至少 6h² 个。再由 `greedy` 按冲突邻域每次丢弃至多六个，取得 r=h² 条。h≥3，阈值满足 2|D|M≤R²、16h²R≤|D|。在 `polynomial` 中取 R 为 |D| 除以 16h² 的向下取整，单一条件 2048h⁴M≤|D| 即可，M=0 单列。

外部测试把证书的单射直接转成 2h²≤|A|。本包未对生成 A 的概率实验追加独立性假设。

## 独立核验

私有目录 `~/mf25-4371/bmbudgetBlind.Is6a78Hw/WitnessSamplingRepro`。Lean 4.37.1 `6be762c4573d467cf3159beda61a8e74cc269a36`，mathlib `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`。新建空构建目录，复用经独立清洁重建及逐项重放的上游共 187 个模块，按来源分为Pools（181）、WitnessRows（6）。核对导入闭包、源文件、编译产物和各自的复验记录。核心源摘要 `987529b58cb5ff4d43152c9d2b4f3c43e099f4c5927b617cccd55462bdc6961c`。

重新编译本包 9 个模块，全部通过 `--trust=0 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false` 和逐模块 `leanchecker -v`。逐个核对 `#print axioms`、直接依赖与声明位置，共 90 个互异常量，含 67 个定理常量，其中源码具名证明 36 个。13 项使用 零项公理、75 项使用 Classical.choice、Quot.sound、propext、2 项使用 Quot.sound、propext。重算的 `AUDIT.json` 与 `DECLARATIONS.tsv` 和形式化工作树逐字节一致。

在保留源与独立上游的私有副本中，从空的 `checked` 开始可按以下命令复核。全量重建上游用[包内命令](../WitnessSampling/README.zh.md)。

```bash
export LEAN_NUM_THREADS=1
python3 -IB ../chain.py verify WitnessSampling >build.log 2>&1
python3 -IB ../chain.py seal WitnessSampling
python3 -IB cross.py
python3 -IB ../prove.py >outside.log 2>&1
```

## 外部引用测试

以下独立下游模块也已通过相同选项的编译、公理检查和单独重放。

```lean
module
public import WitnessSampling.Main

open MultiplicationBudget WitnessRows WitnessSampling
open scoped Pointwise
public section
namespace Outside

theorem distinct_endpoints {A D : Finset ℤ} {h M : ℕ}
    (eq : A.card = D.card) (large : 3 ≤ h)
    (mult : sparse A M) (room : 2048*h^4*M ≤ D.card)
    (bad : 17*(A+D).card < D.card^2) : 2*h^2 ≤ A.card := by
  obtain ⟨_,g,_,_,inc,inj,_⟩ := polynomial eq large mult room bad
  have le := Finset.card_le_card_of_injOn (s := Finset.univ) (t := A) g
    (fun i _ => inc i) inj.injOn
  simpa [mul_comm] using le

end Outside
```

## 复核摘要

前两项按键排序的紧凑 JSON 取摘要。

|对象|SHA-256|
|---|---|
|本包 Lean 源及 check.py 的文件名到摘要映射|`ebd7e4ed88c5b7cfcfd100a604be42aefd539bae9151d8a20c045279265ca9c1`|
|上游模块名到源码摘要映射|`53bab2764cbfde9c75bee18f3c37e60cb1a7ec98b139df2a4cc916020e00a60b`|
|`WitnessSampling/AUDIT.json`|`77efa743443b41c48c85aa16409d46065b14716507e9206e769c019216869d7d`|
|`WitnessSampling/DECLARATIONS.tsv`|`948a357e8aa9a28fb50775103fb96f684416da2da737645487917262fb2dfe6e`|
|`records.json`|`68ab1ab2fd9e831476d16900bcfc851f2dd64f5418eeac739d557d983cbee95c`|
|`GRAPH.json`|`7e07179c0bf3c2313821b790628a77efb71ead7c4acef40ca8387457ec1a2d03`|
|`PROVENANCE.json`|`431a37f306e677095f6855cbac36dcbe205434e779032e04fd6e9ba4250202c1`|
|`ARTIFACTS.json`|`09a785677bc8009e69bac9b86ea38f0ef4d7b57c241cd5c8d0d728bccb055f11`|
|`SEALED.json`|`f81b4391b97418cc4e1c50e72579523b163afe252d99bedf1b07734bd4c2c18e`|
|`../chain.py`|`47884577532506ed955647879151a852f57f9a19b63d540ad8064905a6670b4c`|
|`cross.py`|`5a11ae59f8d558c8811bdc455a4da1840bf8df434b8b6d45fb3f043aee90664b`|
|`../prove.py`|`07fb983b825a0cd379eaf30483419e6f40ab297d1393b49dbb5daa8635291685`|
|`Outside.lean`|`b21fe9f00b5bc1fbc01a5a0c70cd855d6d4178af97d0e302297ba72726a323c0`|
|`outside.log`|`e9bf2c1cf0a635b18181712a89d5e059ab5d87d16aa181f4030b2d64d5b6b421`|
