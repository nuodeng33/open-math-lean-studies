# 第五章局部枢轴费用的独立重建

**第四关通过。** 对照研究提交 `084c682fdabdd61b3dacb44b6bfecb195a22f322` 的 `general-degree/LOCAL-FLAG.md` 与 `ENERGY.md` 前两节的单门重叠估计。原文及摘要由 `cross.py` 在独立目录核对。

## 独立核对

`local_flag` 先从当前可达表选一组普通输入 \(a\ge b\) 和新枢轴 z。费用含超过 a、超过 b 的两部分高行数，另加满足 \(0<v<b,\ a+v>z,\ a+v\notin D\) 的缺行数。旧集包含零。对 \(\beta=\min(b,(z-a)_+)\) 有 \(h(\beta)\le\ell\le c_i\)，其中 \(h\) 为严格高于阈值的旧行数。若 b 为零或 \(z\le a\)，阈值退为零，费用至少为正行数 \(i+1\)。

分拆后的 \(p,q\) 同时满足 \(\ell+p+q\le c_i\)。在阈值以内的正行中先排除至多 p 个第一坐标，再对每个保留的第一坐标分别排除至多 q 个第二坐标。这里保留了第二份集合依赖第一坐标、而预算在前固定的次序。特殊对可插入其和，并不必须插入普通分支的 z。指定某个赋值记录及完整未来输入线另由 `RecordedFlags` 覆盖。

`Selection.overlap_bound` 在 \(a<z\) 的分支对所有容许的行密度给出两倍重叠和的费用上界。零行密度显式为零，普通轮廓的积分为一。`Selection.large` 保留严格的费用与高行数比较，用于下述外部检验。

## 独立编译、重放与复用

私有目录 `~/mf25-4371/bmbudgetBlind.Is6a78Hw/LocalFlagsRepro`。Lean 4.37.1 `6be762c4573d467cf3159beda61a8e74cc269a36`，mathlib `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`，核心 `~/mf25-4371/legacy.2tg5hBeF/v3clean`。

本次从源**重新编译并逐个重放 20 个本地模块**。另有 199 项传递依赖复用Pools（180 项）、ProjectiveSections（19 项）中已独立清洁编译并逐一重放的结果。对全部源与直接导入边重算闭包。每个复用模块的源、直接依赖摘要、编译产物及原独立复验记录均按 `PROVENANCE.json` 逐一核对。检查本地与复用模块的日志多重集，无多计和漏项。校验选项 `--trust=0 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false`，用 `leanchecker -v` 重放。重算的 `AUDIT.json`、`DECLARATIONS.tsv` 与冻结版逐字节一致。本地 209 个互异常量含 81 个源码具名证明和 171 个定理常量。191 条用三项标准公理，15 条仅用 `propext`，2 条无公理，1 条仅用 `Quot.sound`、`propext`。

同一核验链上使用空 `checked` 目录复算。若单独从全空目录重建所有依赖，用 [包内命令](../LocalFlags/README.zh.md) 即可。

```bash
export LEAN_NUM_THREADS=1
python3 -IB ../chain.py verify LocalFlags >build.log 2>&1
python3 -IB cross.py
python3 -IB ../chain.py seal LocalFlags
```

|对象|SHA-256|
|---|---|
|20 个 Lean 源及 check.py 的文件名到摘要映射|`5277cad32c4c15d2237b1776326ba91b3af892be57eb80bf0f60f5f496e02cbf`|
|199 个上游模块名到摘要映射|`0ccc58f331e0b6a17b48fdc6116cc5127c2f445e15a417c0eb1a7e18e35a1544`|
|`AUDIT.json`|`781547183ae066b5bf3fbff846f03aa5b8fb57f0660911512765dd2eb4b6cc0e`|
|`DECLARATIONS.tsv`|`0fa3b9708aa55e3ca7409ccce3c07bebcf255cc88755c1f1927fd7a92479e2b8`|
|独立 `records.json`|`13466574f6b9875285a30f6861ceedb92597942cbde7224ce69e6a001a4f4b66`|
|`GRAPH.json`|`9a4c7574bf62f3de61b8e3388918a9e0eec48d93a30a70e6afcf45e466103d52`|
|`PROVENANCE.json`|`c8bd58b87fd5f104c5bc4fd493f94f8e2ae198cf2358ac0dd734413f66b908a0`|
|`cross.py`|`297d85b3a54561627cda772fdff1b3d3a51a970719595d4a5be02d0bf21a371f`|
|`../chain.py`|`47884577532506ed955647879151a852f57f9a19b63d540ad8064905a6670b4c`|
|`ARTIFACTS.json`|`04f61bd9eef75b658539739d57b3264da17032c8ca8a4ae1b76113a6c978348a`|
|`SEALED.json`|`7bd18d233be35a7d69a54cadfdecefefdba1d0a11204ba74679a27a2e5f2af71`|

前两项映射取按键排序的紧凑 JSON。

## 外部复用

`early_growth` 将费用例外与高行推论合用。若 \(c_i<i+1\) 且从 m 起的行数严格超过 \(c_i\)，同一个普通选择必有 \(b>0,\ z>a,\ z\ge2m\)，并仍满足原费用上界。 以下 `Outside.lean` 以相同选项通过编译、公理打印及模块重放，仅用标准公理。文件 SHA-256 为 `28264361bb7998e726b1c37413a872246d09e5a0f0ac0c589906bdcc4052e47c`。

```lean
module
import LocalFlags.Main

open MultiplicationBudget ProjectiveSections LocalFlags CutRanks Variations Specialization
namespace Outside

theorem early_growth {K : Type} [Field K] [CharZero K] {P : Route K}
    {b n i m : ℕ} {D : Finset ℕ} (valid : P.Valid b n) (hi : i < n)
    (old : State P i D) (few : P.loss ⊤ i < i+1)
    (many : P.loss ⊤ i < (D.filter fun j => m ≤ j).card) :
    ∃ a d z, Selection P i D a d z ∧ 0 < d ∧ a < z ∧ 2*m ≤ z ∧
      charge D a d z ≤ P.loss ⊤ i := by
  obtain ⟨a,d,z,p,le,_,bad,_⟩ := local_flag valid hi old
  have h := not_or.mp (fun e => few.not_ge ((bad e).trans le))
  exact ⟨a,d,z,p,Nat.pos_of_ne_zero h.1,lt_of_not_ge h.2,
    (p.large many le_rfl).2,le⟩

end Outside
```
