# 第五章枢轴特化与切口约束独立复现

**第四关通过。** 入口 `Specialization.Main`。在研究提交 `084c682fdabdd61b3dacb44b6bfecb195a22f322` 上取 [PROB-PACK](../../MultiplicationBudget/general-degree/PROB-PACK.md) 第 1 节，SHA-256 为 `1d7d10c4a60422fd9f09352e660a5304034136df9673c25d467fdb809177131b`。审查边界是供后续抽样使用的选择、延伸和切口不等式。随机池、卷积衰减及渐近首项留给后续包。

## 数学复核

`necessary` 从所有输出上不存在非零有理多项式恒等式出发，量化同一特征零域的独立点、有效门数 \(n\le m\)、原始程序、导子损失 \(c_i\) 及枢轴状态。沿用已验的 `Variations.estimate`，保留 \(r+\sum_{i<n}c_i\le H(n)=n^2+4n+1\) 及门子集上的能量界。门从零计数，状态 \(D\) 是执行门 \(i\) 之前的 \(i+2\) 个非负整数，零也在枢轴表内。

1. `Reached` 要求存在一个赋值子环和具有完整枢轴单位阵的表，并保存冻结导子下的稳定性。研究稿用射影纤维。这里以整性和导子达到选择所需的结论。固定被允许导子消掉的整系数环 \(R\)，令 \(I\) 为它与赋值非单位理想的交。`local_base` 用 \(1+vu\) 的逆元仍被消掉证明 \(I\) 落在 Jacobson 根中。
2. 对坐标生成的模 \(M\) 和可选坐标生成的 \(H\)，若有 \(M^{u+1}\subseteq HM^u\)，则消掉可选坐标的任一允许导子也消掉全部坐标。`forced` 对非零坐标在常数域上的有限模使用乘法的整性判据，再用特征零可分性。反之，`reduce_all` 由有限生成元及 Nakayama 引理取出某个非零分母 \(z\)，使每个 \(u\) 都有 \(z^{u+1}\notin(H+IM)M^u\)。`proper_lift` 在相应的比值环上构造真理想及支配它的赋值子环，使 \(M/z\) 整而 \(H/z\) 消失。最大的单位坐标本应可选，矛盾。`options_rank` 因而能从投影到这些坐标后的单射得到数量下界。
3. 第一操作数选定后冻结它，保证选取第二操作数时旧表和第一个首项保留。`Reached.choose` 先取非空 \(F\subseteq D\)，对每个 \(x\in F\) 再取非空 \(G_x\subseteq D\)。两次排除数的和至多 \(c_i\)。每个 \(y\in G_x\) 都可使下一状态包含 \(D\) 和 \(x+y\)，依靠同一赋值子环下归一化乘积的次数加法。这里允许 \(x=y\) 或 \(x+y\in D\)。新门在原域上的新鲜性保证表扩大一维，所选和可以是旧枢轴。任意中间状态可再延伸，故每次选择允许依赖整个此前过程。
4. `specialized_cut` 在同一个赋值子环上为切口前缀、原始反向乘子空间、乘积空间加低次空间取表。对 \(k+l=n\) 及 \(i\le k\)，记 \(c=\sum_{j<i}c_j\)。同一个乘子枢轴集 \(A\) 满足
   \[
   (k+2)(2l+1)+r+c\le(k+2)|A|+H(n),\qquad
   |\{z\in D+A:z>r\}|+r+c\le H(n).
   \]
   直接读出占额外一槽。取 \(i=0\) 和 \(H(n)-r=E\)，首式给 \(|A|\ge 2l+1-E/(k+2)\)。次式从超过 \(r\) 的枢轴与 \(0,\ldots,r\) 不相交得到。原始切口上的秩约束足够，无须特化后的程序保留系数独立性，也无须在特化点重算导数。

## 空目录复验

```bash
export LEAN_NUM_THREADS=1
python3 -IB Specialization/check.py --core-build "$CORE" --build-dir "$PWD/checked" \
  --report "$PWD/records.json" --replay-lock "$PWD/local-replay.lock"
```

使用已验的 `Legacy4371` 核心。Lean 4.37.1 `6be762c4573d467cf3159beda61a8e74cc269a36`，mathlib `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`，`--trust=0 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false`。独立核对源码字节及日志多重集，158 个上游和 23 个本包模块各编译及 `leanchecker -v` 重放一次。上游包括 11 个 Connections、24 个 BudgetAsymptotics、43 个 TaperedConstruction、29 个 ReverseBounds、20 个 CutRanks、31 个 Variations。本包 246 个互异常量，含 181 个定理常量和 93 条源码具名证明。240 项依赖三项标准公理，6 项仅 `propext`。逐行比对声明表的名称、行号、公理和直接依赖。

|对象|SHA-256|
|---|---|
|23 份 Lean 源与 check.py 的文件名到摘要映射|`762f11ab5b1c0256d1e75e2e1fbafbb333334f433aa18ffff7f2d878acb0f458`|
|158 个上游模块名到摘要映射|`75ade998702b149540239323efa9a165a0054b6c837c6410b342ca410041346f`|
|`AUDIT.json`|`e90aff616c032d05dc6c16ada6e3dcfcde694282c7f414d5852cce1ae069055a`|
|`DECLARATIONS.tsv`|`fe2bcd177d867d4a124e3a5c3852bf7fb6f48369184c4d55c95467863e4045ee`|
|独立生成逐常量记录|`5c2e7c472872c2b37370ad9b7488fb06a0a289c2494c156ad5377daa921e00b9`|

映射按键排序取紧凑 JSON。外部测试先由 `Branches` 推出零损失门可指定任意一对枢轴，继而证明连续 \(j\) 个零损失门能将任一枢轴增至 \(2^jx\) 且保留原集合。再从 `necessary` 提取对每个原始切口无前缀收费的两式。`Outside.lean` 摘要 `2c06e8bbec3e65da47e1c1d341c6667cd843cb79241a9fcbf2ca8a1c3679849c`。三项均以相同严格选项编译、打印公理并重放，公理只有 `propext`、`Classical.choice`、`Quot.sound`。

```lean
module
import Specialization.Main

open MultiplicationBudget
open Specialization AlgebraicBoundary ReverseBounds
namespace Outside

variable {n r i j m : ℕ} {c : ℕ → ℕ} {D : Finset ℕ}
  {initial : ℕ → Finset ℕ} {states : ℕ → Finset ℕ → Prop}

theorem free_pair (b : Branches n r c initial states) (h : states i D)
    (hi : i < n) (hc : c i = 0) {x y : ℕ} (hx : x ∈ D) (hy : y ∈ D) :
    ∃ E, D ⊆ E ∧ states (i+1) E ∧ x+y ∈ E := by
  obtain ⟨F,sub,⟨z,hz⟩,pick⟩ := b.choose i hi D h
  obtain ⟨_,_,_,small,_⟩ := pick z hz
  have eq : F = D := Finset.eq_of_subset_of_card_le sub (by omega)
  obtain ⟨G,sg,_,tiny,go⟩ := pick x (eq.symm ▸ hx)
  have eg : G = D := Finset.eq_of_subset_of_card_le sg (by omega)
  exact go y (eg.symm ▸ hy)

theorem double_run (b : Branches n r c initial states) (h : states i D)
    (hi : i+j ≤ n) (hc : ∀ t < j, c (i+t) = 0) {x : ℕ} (hx : x ∈ D) :
    ∃ E, D ⊆ E ∧ states (i+j) E ∧ 2^j*x ∈ E := by
  induction j with
  | zero => exact ⟨D,le_rfl,h,by simpa using hx⟩
  | succ j ih =>
    obtain ⟨E,sub,he,large⟩ := ih (by omega) (fun t ht => hc t (by omega))
    obtain ⟨W,inc,hw,growth⟩ := free_pair b he (by omega) (hc j (by omega)) large large
    exact ⟨W,sub.trans inc,hw,by rw [pow_succ',mul_assoc,two_mul];exact growth⟩

theorem original_cut (h : NoIdentity m r) :
    ∃ n ≤ m, ∀ k l, k+l=n → ∃ D : Finset ℕ, D.card = k+2 ∧
      ∃ A : Finset ℕ, (k+2)*(2*l+1)+r ≤ (k+2)*A.card + CutRanks.totalCost n ∧
        (CutRanks.overflows r D A).card+r ≤ CutRanks.totalCost n := by
  obtain ⟨_,_,_,_,n,_,le,_,_,_,_,_,b,_⟩ := necessary h
  refine ⟨n,le,fun k l hk => ?_⟩
  have ho := b.original k (by omega)
  obtain ⟨A,ha,hb⟩ := (b.cut k l hk _ ho 0 (Nat.zero_le _)).exists_set
  rw [hk] at ha hb
  exact ⟨_,b.card k (by omega) _ ho,A,by omega,by omega⟩

end Outside
```
