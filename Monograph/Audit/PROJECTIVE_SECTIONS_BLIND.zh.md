# 第五章输入射影对的独立重建

**第四关通过。** 取研究提交 `084c682fdabdd61b3dacb44b6bfecb195a22f322` 的 `general-degree/LOCAL-FLAG.md` 开头及 `PROB-PACK.md` 第一节。原文 SHA-256 依次为 `e228fe518b830b337183564375d0b0e1c0f18d9f9537a248fc58f6365ffb57c3`、`1d7d10c4a60422fd9f09352e660a5304034136df9673c25d467fdb809177131b`。

## 独立核对

固定第 i 个零起始门以前的枢轴表，包含常数行，故 \(|D|=i+2\)。`ordinary_pair` 同时接受给定赋值环、其上的整基表、特征零保障及既有行受冻结导子逐项固定的条件。检查两输入非零的来源为新门的严格增维。两次射影归一化各消耗一个标量，用相对于已固定系数像的联合微分秩而非两边分别计数，结论是
\[
 2|D|\le c_i+\operatorname{rank}(\mathrm dx',\mathrm dy')+2 .
\]
亏损仍按原始路线计算。取得的同一赋值扩张给出两条归一化输入线和下一张记录，所选行号之和属于扩张后的枢轴集。若和已在旧集中，定理允许新枢轴落在别处。

`state_start` 在任意原始前缀由平凡赋值与枢轴唯一性取得初态。`State.next` 用上段结果逐次延长，后续选择依赖已到达的表。此步没有要求低位的每一种特殊选择或费用分拆，后者由相邻包处理。

## 独立编译、重放与复用

私有目录 `~/mf25-4371/bmbudgetBlind.Is6a78Hw/ProjectiveSectionsRepro`。Lean 4.37.1 `6be762c4573d467cf3159beda61a8e74cc269a36`，mathlib `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`，核心 `~/mf25-4371/legacy.2tg5hBeF/v3clean`。

本次从源**重新编译并逐个重放 20 个本地模块**。另有 180 项传递依赖复用Pools（180 项）中已独立清洁编译并逐一重放的结果。对全部源与直接导入边重算闭包。每个复用模块的源、直接依赖摘要、编译产物及原独立复验记录均按 `PROVENANCE.json` 逐一核对。检查本地与复用模块的日志多重集，无多计和漏项。校验选项 `--trust=0 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false`，用 `leanchecker -v` 重放。重算的 `AUDIT.json`、`DECLARATIONS.tsv` 与冻结版逐字节一致。本地 167 个互异常量含 64 个源码具名证明和 131 个定理常量。146 条用三项标准公理，18 条仅用 `propext`，2 条无公理，1 条仅用 `Quot.sound`、`propext`。

同一核验链上使用空 `checked` 目录复算。若单独从全空目录重建所有依赖，用 [包内命令](../ProjectiveSections/README.zh.md) 即可。

```bash
export LEAN_NUM_THREADS=1
python3 -IB ../chain.py verify ProjectiveSections >build.log 2>&1
python3 -IB cross.py
python3 -IB ../chain.py seal ProjectiveSections
```

|对象|SHA-256|
|---|---|
|20 个 Lean 源及 check.py 的文件名到摘要映射|`012346af4b190f54b5488b28cb6c6b1b38ef3333f75e601e659e2e80fe603734`|
|180 个上游模块名到摘要映射|`ad5da810fbceffac87b49e0bcccc231dc647c30133a2721706bbb9d3202d2978`|
|`AUDIT.json`|`ae86aedc46737b3417c45fc43491a1bbcac807f7abeacbf8b6a05b3ac22ecae9`|
|`DECLARATIONS.tsv`|`318ed4e1eccfb17906d80dbff3dc4f4b8808622490893517e40446f70c26bd9a`|
|独立 `records.json`|`ff6428c0fe6aa4631aa5d5bdc8f2fb6acc7d5254d95be0ce4012179ba90d3a9a`|
|`GRAPH.json`|`eff6daac3324a5c4befe64a2e53dcb0b0f228618ce4e6a13c7afdb3506783474`|
|`PROVENANCE.json`|`837a6fe4cb6373858cbc173311b15a55682f03ce9934e86cff7ce12e6d3e6d92`|
|`cross.py`|`acc12671cfdabef73fbefa167667378a6c3ad8af8a414d92a5d8212e30ec9570`|
|`../chain.py`|`47884577532506ed955647879151a852f57f9a19b63d540ad8064905a6670b4c`|
|`ARTIFACTS.json`|`b4c14934f456f426d80625844b772a67498017903b6f531f4e14920012c7c98d`|
|`SEALED.json`|`36ef6bc71345575906db8eb5a4be23ae517e89c29a315629e368b0caeb669ada`|

前两项映射取按键排序的紧凑 JSON。

## 外部复用

`every_stage` 从任意合法的原始前缀 i 出发，用原始全程长度作上界，独立归纳至任意 \(i\le j\le n\)。结果给出包含全部旧行、基数恰为 \(j+2\) 的可达记录。 以下 `Outside.lean` 以相同选项通过编译、公理打印及模块重放，仅用标准公理。文件 SHA-256 为 `66ed086b43b2e3e4cf006f757c9a6489feec87722eb4185551f8865b24fa98c9`。

```lean
module
import ProjectiveSections.Main

open MultiplicationBudget ProjectiveSections CutRanks Variations Specialization
namespace Outside

theorem every_stage {K : Type} [Field K] [CharZero K] {P : Route K} {b n i j : ℕ}
    (valid : P.Valid b n) (hi : i ≤ j) (hj : j ≤ n) :
    ∃ D, P.old i ⊆ D ∧ State P j D ∧ D.card = j+2 := by
  induction j,hi using Nat.le_induction with
  | base =>
    have h := state_start valid hj
    exact ⟨_,Finset.Subset.refl _,h,h.reached.card valid hj⟩
  | succ j _ ih =>
    obtain ⟨D,d,h,_⟩ := ih (by omega)
    obtain ⟨E,e,q⟩ := h.next valid hj
    exact ⟨E,d.trans e,q,q.reached.card valid hj⟩

end Outside
```
