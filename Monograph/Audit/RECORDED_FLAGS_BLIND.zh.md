# 第五章固定记录与完整提升的独立重建

**第四关通过。** 独立取研究提交 `084c682fdabdd61b3dacb44b6bfecb195a22f322` 的 `general-degree/LOCAL-FLAG.md` 与 `PROB-PACK.md` 第一节，原文摘要分别为 `e228fe518b830b337183564375d0b0e1c0f18d9f9537a248fc58f6365ffb57c3`、`1d7d10c4a60422fd9f09352e660a5304034136df9673c25d467fdb809177131b`。

## 独立核对

`recorded` 的输入包括指定的 O、保留有理数的条件和该 O 下已经取得的 `Record`。普通分支给出 `Selection` 及 `complete`。总预算先对普通费用和两层排除数一次分拆。低位正行中的第一份允许表只依赖已固定的普通选择，第二份允许表可以随第一坐标改变。每个保留对各自有完整提升，允许其新枢轴和扩张赋值随选择变化。定理未把所有备选对强制放入同一个提升。

`complete` 要求新枢轴 z 确实不在旧表中，输入行号之和在新表中。相同的见证赋值给出旧前缀保持、指定两输入线及次数、从下一时刻到原路线终点的整段记录，并保持旧枢轴和已选行号之和。两输入可交换。`complete.current` 可重新提取作为下一次选择起点的记录。检查中区分了只保存当前枢轴集合和实际保存全部既有输入线两种条件。

## 独立编译、重放与复用

私有目录 `~/mf25-4371/bmbudgetBlind.Is6a78Hw/RecordedFlagsRepro`。Lean 4.37.1 `6be762c4573d467cf3159beda61a8e74cc269a36`，mathlib `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`，核心 `~/mf25-4371/legacy.2tg5hBeF/v3clean`。

本次从源**重新编译并逐个重放 6 个本地模块**。另有 218 项传递依赖复用LocalFlags（19 项）、Pools（180 项）、ProjectiveSections（19 项）中已独立清洁编译并逐一重放的结果。对全部源与直接导入边重算闭包。每个复用模块的源、直接依赖摘要、编译产物及原独立复验记录均按 `PROVENANCE.json` 逐一核对。检查本地与复用模块的日志多重集，无多计和漏项。校验选项 `--trust=0 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false`，用 `leanchecker -v` 重放。重算的 `AUDIT.json`、`DECLARATIONS.tsv` 与冻结版逐字节一致。本地 52 个互异常量含 19 个源码具名证明和 28 个定理常量。52 条用三项标准公理。

同一核验链上使用空 `checked` 目录复算。若单独从全空目录重建所有依赖，用 [包内命令](../RecordedFlags/README.zh.md) 即可。

```bash
export LEAN_NUM_THREADS=1
python3 -IB ../chain.py verify RecordedFlags >build.log 2>&1
python3 -IB cross.py
python3 -IB ../chain.py seal RecordedFlags
```

|对象|SHA-256|
|---|---|
|6 个 Lean 源及 check.py 的文件名到摘要映射|`a0a7e7a4aa014962f6cdcc786b6d08696d4512da0cf59875b671f879415f6b90`|
|218 个上游模块名到摘要映射|`904b098472c237166fc049e4522b349a559a2f19e8141ecc5af60eea3dfe7d95`|
|`AUDIT.json`|`25e6f91bc0632e9600c1b354dc194095ad066199deb99c13390ba633e5ea6946`|
|`DECLARATIONS.tsv`|`d6a6d16bb6748733053d4c68b5d4528b3058b4d306d2293786929c10cfc57591`|
|独立 `records.json`|`b93255ee389aaa22417c5e7a2de26ad399a58cfbe889ec56b243e5ac75a746a8`|
|`GRAPH.json`|`221a3541c2e06704ebffe695e773ff9141348a55acd39dabce7558f2917498b3`|
|`PROVENANCE.json`|`cb88ec30a5e39eb5521217d522343b503509329dc2d235eed6b0497d52b85ec1`|
|`cross.py`|`a51d947b556ca0b9b62ca3e153ebbf9ec7b30d8ef89a4467a6056af5fd1b300f`|
|`../chain.py`|`47884577532506ed955647879151a852f57f9a19b63d540ad8064905a6670b4c`|
|`ARTIFACTS.json`|`6d840db95340be48ae77507acac4b6674420027e315009eb11eb37cb331f38f8`|
|`SEALED.json`|`61fc4801f65f2f8661238b3eb83347522896e1d153775dbf39e3032bc396392c`|

前两项映射取按键排序的紧凑 JSON。

## 外部复用

`special_lift` 显式加入候选数条件，即每组普通选择均满足低位候选数加普通费用严格超过原亏损。由两层基数估计分别取出许可元素，得到同一给定 O 的普通提升和特殊提升。 以下 `Outside.lean` 以相同选项通过编译、公理打印及模块重放，仅用标准公理。文件 SHA-256 为 `77da0f394465cbb88a165330916743d507d0639dcb96b963690065948224c7bf`。

```lean
module
import RecordedFlags.Main

open MultiplicationBudget ProjectiveSections LocalFlags RecordedFlags CutRanks Variations Specialization
namespace Outside

theorem special_lift {K : Type} [Field K] [CharZero K] {P : Route K}
    {b n i : ℕ} {D : Finset ℕ} {O : ValuationSubring K}
    (valid : P.Valid b n) (hi : i < n) (rat : Rational O) (old : Record P i O D)
    (room : ∀ a c z, Selection P i D a c z →
      P.loss ⊤ i < (positive D (threshold a c z)).card+charge D a c z) :
    ∃ a c z x y u, complete P i n O D a c z ∧ complete P i n O D x y u ∧
      x ∈ positive D (threshold a c z) ∧ y ∈ positive D (threshold a c z) := by
  obtain ⟨a,c,z,p,q,h,offer,cap,F,sub,size,next⟩ := recorded valid hi rat old
  have h₁ := room a c z h
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < F.card by omega)
  obtain ⟨G,sub',size',lift⟩ := next x hx
  obtain ⟨y,hy⟩ := Finset.card_pos.mp (show 0 < G.card by omega)
  obtain ⟨u,good⟩ := lift y hy
  exact ⟨a,c,z,x,y,u,offer,good,sub hx,sub' hy⟩

end Outside
```
