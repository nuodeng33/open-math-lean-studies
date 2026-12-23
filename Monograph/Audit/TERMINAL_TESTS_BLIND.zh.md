# 第五章末端样本与截面费用的独立重建

**第四关通过，范围限于下列声明。** 核对研究提交 `084c682fdabdd61b3dacb44b6bfecb195a22f322` 的 `MultiplicationBudget/general-degree`。

- `SECOND-TERM.md` 原文 SHA-256 为 `6773bcf8b9aa11b0f1253c1bab3fbb1e498c7ebbd0c055436cc5c97a586840ea`。
- `SUMSET-WITNESSES.md` 原文 SHA-256 为 `c21c68c387724652669cb3252b5b2510b77cd66be12dd7256e08777d308b0c1f`。

## 原稿与 Lean 结论

核对 SECOND-TERM 第 4 节和 SUMSET-WITNESSES 的同时和集结论。`Ready.select` 在同一有限抽取上同时控制小终值、互异端点的重复差值、坏和集证书。输入有真实样本和参考样本之间的 `Compared`、参考原子上界及各实际终值列的单射。检验 8h²≤u 与严格的 2cb+2·charge<1，后者保证三类坏情形不能覆盖所有结果。

`Ready.extract` 还要求 `Stage`、2a≤m、2048h⁴·3h²≤a，取得同一可达状态 D 和恰有 a 个元素的 A，A 在目标次数以上，差值重数至多 3h²。`Expands` 对每个至少与 A 等势的自然数集合给出和集界。较大的集合先截取等势子集，再利用包含关系。

`Ready.necessary` 通过给定分支系统的截面约束，在储备与费用假设下推出 a²≤17e。外部测试从截面引理验证非空 A 必消耗正整数费用。未把这些前提视为任何预算下已经无条件成立。

## 独立核验

私有目录 `~/mf25-4371/bmbudgetBlind.Is6a78Hw/TerminalTestsRepro`。Lean 4.37.1 `6be762c4573d467cf3159beda61a8e74cc269a36`，mathlib `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`。新建空构建目录，复用经独立清洁重建及逐项重放的上游共 273 个模块，按来源分为Pools（246）、WitnessCodes（13）、WitnessRows（6）、WitnessSampling（8）。核对导入闭包、源文件、编译产物和各自的复验记录。核心源摘要 `987529b58cb5ff4d43152c9d2b4f3c43e099f4c5927b617cccd55462bdc6961c`。

重新编译本包 10 个模块，全部通过 `--trust=0 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false` 和逐模块 `leanchecker -v`。逐个核对 `#print axioms`、直接依赖与声明位置，共 70 个互异常量，含 50 个定理常量，其中源码具名证明 21 个。7 项使用 零项公理、58 项使用 Classical.choice、Quot.sound、propext、1 项使用 Quot.sound、propext、4 项使用 propext。重算的 `AUDIT.json` 与 `DECLARATIONS.tsv` 和形式化工作树逐字节一致。

在保留源与独立上游的私有副本中，从空的 `checked` 开始可按以下命令复核。全量重建上游用[包内命令](../TerminalTests/README.zh.md)。

```bash
export LEAN_NUM_THREADS=1
python3 -IB ../chain.py verify TerminalTests >build.log 2>&1
python3 -IB ../chain.py seal TerminalTests
python3 -IB cross.py
python3 -IB ../prove.py >outside.log 2>&1
```

## 外部引用测试

以下独立下游模块也已通过相同选项的编译、公理检查和单独重放。

```lean
module
public import TerminalTests.Main

open MultiplicationBudget TerminalTests Specialization
public section
namespace Outside

theorem positive_cost {A D : Finset ℕ} {k l d t e : ℕ}
    (growth : Expands A) (live : A.Nonempty) (constraint : Constraint D k l d t)
    (sub : A ⊆ D) (high : ∀ i ∈ A, d < i)
    (reserve : (k+2)*A.card+e ≤ (k+2)*(2*l+1))
    (budget : CutRanks.totalCost (k+l) ≤ d+t+e) : 0 < e := by
  have h := growth.cut constraint sub high reserve budget
  have h' := pow_pos (Finset.card_pos.mpr live) 2
  omega

end Outside
```

## 复核摘要

前两项按键排序的紧凑 JSON 取摘要。

|对象|SHA-256|
|---|---|
|本包 Lean 源及 check.py 的文件名到摘要映射|`ad4073b7730166194082a1abc9731e35a66c132b7d20f0a601f59410fca6518f`|
|上游模块名到源码摘要映射|`b5821f098684720aca5427f5ca09d8d5a119b60228b6b303e2f41ba811f8c533`|
|`TerminalTests/AUDIT.json`|`6a79dc7fe165ff9aaba38f9b04d822b773cec96590ce39d9f53b082cd08f3046`|
|`TerminalTests/DECLARATIONS.tsv`|`bab908e2ed83f0acd8adf5d2e2bc9e8c3b9f44df92499e69cee477bc6656dbf2`|
|`records.json`|`00b9467c2f2ed99ca66bbbb94d2e5d3e991f785e379e6bd3423351141696d67a`|
|`GRAPH.json`|`cd9875c966e7ccc7be187923b88356889b77f34566506c70be8e076a9e7f0d96`|
|`PROVENANCE.json`|`4c27265ab9d7e983220cbb7d1855531ca1c4273c28943c98686dd453429b97df`|
|`ARTIFACTS.json`|`0f99776cc46a8be6e325c11e1dbb45b17b3231b2190f383f55099673c98a1d08`|
|`SEALED.json`|`2c9ae9c03da1e32bff26eca93706f7fb95ba85a0967e7f8c67dd03b915202bae`|
|`../chain.py`|`47884577532506ed955647879151a852f57f9a19b63d540ad8064905a6670b4c`|
|`cross.py`|`dc0f9d79d935c7ad4a6fe9e9c4a8351e74f08897e07202f46c609727de51c2a7`|
|`../prove.py`|`07fb983b825a0cd379eaf30483419e6f40ab297d1393b49dbb5daa8635291685`|
|`Outside.lean`|`66bb5884a7a43ae8cf3092224e6a499aed33ba408f644e688d2cb82711d3340e`|
|`outside.log`|`72ee0447c2e695fb19e07b0ba89600013b68bf78ef05da00f22fd037de04a607`|
