# 第五章末端池构造与条件性障碍的独立重建

**第四关通过，范围限于下列声明。** 核对研究提交 `084c682fdabdd61b3dacb44b6bfecb195a22f322` 的 `MultiplicationBudget/general-degree`。

- `SECOND-TERM.md` 原文 SHA-256 为 `6773bcf8b9aa11b0f1253c1bab3fbb1e498c7ebbd0c055436cc5c97a586840ea`。
- `PROB-PACK.md` 原文 SHA-256 为 `1d7d10c4a60422fd9f09352e660a5304034136df9673c25d467fdb809177131b`。

## 原稿与 Lean 结论

对照 SECOND-TERM 第 4 节和 PROB-PACK 第 2 至 4 节。这里核验的是单一源的有限构造。`gates` 把上一层宽度取为下一层的 16 倍，末两层要求父项互异。`gate_bound` 给出 gates(d+2,m)+m≤2·16^(d+2)m。该常数安排与原稿的简化示例不同。源须限制任意至多 f 元集合的质量和双样本原子，另有 `Economy` 对宽度、深度和所需比较元数的限制。

`finish` 在给定时间表与可达分支系统下，产生同一次抽取的完整末端状态、参考分布和比较估计。检查 `required` 用 2^(d+1) 重独立和的原子上界约束参考值，随后调用末端测试。给定费用、容量、抽样及截面条件时结论为 a²≤17e。`obstruction` 允许初始源只在某个可达状态内，通过 `rebase` 更换指定初始集合。由 a²>17e 得矛盾。

外部测试连续更换两个不同时间的初始集合，各自仍取指定值。该测试仅涉及同一状态系统的指定初始集合，并未把两个单独可达状态断言为同一路径上的前后状态。这里仍需上游提供源、规模和费用条件。

## 独立核验

私有目录 `~/mf25-4371/bmbudgetBlind.Is6a78Hw/TerminalTreeRepro`。Lean 4.37.1 `6be762c4573d467cf3159beda61a8e74cc269a36`，mathlib `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`。新建空构建目录，复用经独立清洁重建及逐项重放的上游共 282 个模块，按来源分为Pools（246）、TerminalTests（9）、WitnessCodes（13）、WitnessRows（6）、WitnessSampling（8）。核对导入闭包、源文件、编译产物和各自的复验记录。核心源摘要 `987529b58cb5ff4d43152c9d2b4f3c43e099f4c5927b617cccd55462bdc6961c`。

重新编译本包 9 个模块，全部通过 `--trust=0 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false` 和逐模块 `leanchecker -v`。逐个核对 `#print axioms`、直接依赖与声明位置，共 79 个互异常量，含 58 个定理常量，其中源码具名证明 19 个。19 项使用 零项公理、56 项使用 Classical.choice、Quot.sound、propext、4 项使用 propext。重算的 `AUDIT.json` 与 `DECLARATIONS.tsv` 和形式化工作树逐字节一致。

在保留源与独立上游的私有副本中，从空的 `checked` 开始可按以下命令复核。全量重建上游用[包内命令](../TerminalTree/README.zh.md)。

```bash
export LEAN_NUM_THREADS=1
python3 -IB ../chain.py verify TerminalTree >build.log 2>&1
python3 -IB ../chain.py seal TerminalTree
python3 -IB cross.py
python3 -IB ../prove.py >outside.log 2>&1
```

## 外部引用测试

以下独立下游模块也已通过相同选项的编译、公理检查和单独重放。

```lean
module
public import TerminalTree.Main

open MultiplicationBudget TerminalTree Specialization Finset
public section
namespace Outside

theorem rebase_two {n r i j : ℕ} {fees : ℕ → ℕ} {initial : ℕ → Finset ℕ}
    {states : ℕ → Finset ℕ → Prop} {D E : Finset ℕ}
    (game : Branches n r fees initial states)
    (earlier : i < j) (left : states i D) (right : states j E) :
    ∃ alt, Branches n r fees alt states ∧ alt i = D ∧ alt j = E := by
  refine ⟨_,rebase (rebase game left) right,?_,Function.update_self ..⟩
  rw [Function.update_of_ne earlier.ne,Function.update_self]

end Outside
```

## 复核摘要

前两项按键排序的紧凑 JSON 取摘要。

|对象|SHA-256|
|---|---|
|本包 Lean 源及 check.py 的文件名到摘要映射|`fa2557258fe7f3d95ef326507cd0c1f128d6d7777b2a12abe7a5c26152e801e4`|
|上游模块名到源码摘要映射|`93a4d84a99823b72392cb466fda38eaf7cc03384290cf41cf3d9fc40047cffd3`|
|`TerminalTree/AUDIT.json`|`dd56211e30fe938ea480548d1a85baff31d4b49364a97c3b691f7501126a5420`|
|`TerminalTree/DECLARATIONS.tsv`|`84e2fef8beade3fd91e61dccd8e89c46ef8c629923bb0b143ee8befa73441081`|
|`records.json`|`b81ed9e338a155dd45f084f37cd10efe383a3760af8219b606ed6cacd1322aa7`|
|`GRAPH.json`|`d9f4bbfc4d16e1d1914c86536b83df4cc20e84985b93000949cf4cffcd13988b`|
|`PROVENANCE.json`|`cf2b45bd0cda16e3321985778eb092dda1fbb822ee155bd546b70d43dbc24be6`|
|`ARTIFACTS.json`|`24f6a5784a72c4c0facada20d667e87f4cdbbefc157789005265373da77a5de8`|
|`SEALED.json`|`d21d11be4e5961607bf13df96a327c69aff4fd6fa4c5a9ac1cb6ec758488953d`|
|`../chain.py`|`47884577532506ed955647879151a852f57f9a19b63d540ad8064905a6670b4c`|
|`cross.py`|`769114845e0bd46d12b5d277fa21f5a88de358d375dd64bff833e780e6bac563`|
|`../prove.py`|`07fb983b825a0cd379eaf30483419e6f40ab297d1393b49dbb5daa8635291685`|
|`Outside.lean`|`374afd0504d114805fa902f1c03840f57279235d3a3b045f07113835a7a37451`|
|`outside.log`|`86d9863b84552016cb8839c37a9fd6a4002e3371faf5ba0e51876c404df4f117`|
