# 第五章　前向选择、碰撞及终点排除的独立复现

**第四关通过。** 对照研究提交 `084c682fdabdd61b3dacb44b6bfecb195a22f322` 的 [PROB-PACK](../../MultiplicationBudget/general-degree/PROB-PACK.md) 第 2 至 5 节。原稿 SHA-256 为 `1d7d10c4a60422fd9f09352e660a5304034136df9673c25d467fdb809177131b`。本次核对 [Pools](../Pools/Main.lean) 的有限概率矛盾。常数与层数能同时选到的渐近论证归 `SharpLimits`。

## 一、从有限样本到切口费用

* 固定任意非空有限标号空间，允许标号的值重复。初值在原始开始时的表中。单个原子与 \(2^d\) 个独立初值之和的最大原子分别不超过 \(p,\rho\)。`Scheme.success` 量化任意 `Branches`，可用门须按原次序，间隙也依靠系统的扩展性实际走完。`Timeline` 没有将后续枢轴预先放进初值支撑。
* 在每条已经实现的历史上抽有序父对。宽度 \(n\) 的普通层使用 \(2f+n\) 个排除项，末两层使用 \(2f+5n+1\) 个并强制各层父索引互异。若源原子上界为 \(p_0\)，排除数为 \(s\)，则 \(b(1-sp_0)\ge1,\ b\ge1\) 保证可接受对存在。`Transition` 保留任意非负前史权，在 \(N\) 个源索引中点名 \(q\) 个门的父对时至多损失 \((b/N^2)^q\)。这允许未来的接受集依赖此前全部选择。
* 重复父索引按出现总数减像集势计为 \(e\)。每次多余出现至多迫使两个子坐标固定，其余位置可用 `Exchange` 的对合独立重抽。`Resilience` 对任意固定坐标子集及任意填入值比较平均。`Moment` 估计 \(w^{2e}\) 的均值，因而普通层检验 \(v\) 个位置的代价由 \(c\) 变为至多 \(bc^2(1+2vw^2/N)^2\)，上层要能检验 \(2v\) 个位置。`Reference` 在每层把独立卷积次数翻倍。
* 末两层各终点对应四个互异祖先，检验 \(H+1\) 个有向差须保留至少 \(8(H+1)\) 个祖先位置。第一对确定差值，之后每对只要有一个自由位置，固定其余位置便至多有一种值。由此得到 \(\rho^H\)。小终点的自由位置上界是 \((r+1)\rho\)。全固定时分别用 \(1\le \rho w^8,\ 1\le B w^4\)。设末宽 \(k>0,\ 2a\le k,\ C\ge b_2b_1^2c^4,\ B\ge(r+1)\rho\)。`Avoidance` 用
  \[
     2 C B+(k C)^{2(H+1)}\rho^H<1
  \]
  得到某个真实终点和至少 \(a\) 个严格超过 \(r\) 的不同枢轴，排除端点全部互异的 \(H+1\) 对同差。估计小终点的部分按坏终点所占比例取均值，无需排除全部小点。
* `blocked` 从原始模型的无有理恒等式假设和 `Scale.Efficient` 取同一个独立点、费用表和可达系统。`Scale.enough` 给出可用门，深度约束保证上游分散估计适用，`Scale.unavoidable` 则要求刚排除的同差配对。两项调用的切口、实际费用和门的总预算相同。

## 二、独立清洁编译

私有目录 `~/mf25-4371/bmbudgetBlind.Is6a78Hw/PoolsRepro`，只复用已核验的核心 `CORE=~/mf25-4371/legacy.2tg5hBeF/v3clean`。Lean 4.37.1 `6be762c4573d467cf3159beda61a8e74cc269a36`，mathlib `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`。在复制的原始包布局、空输出目录执行

```bash
export LEAN_NUM_THREADS=1
python3 -IB Pools/check.py --core-build "$CORE" --build-dir "$PWD/checked" \
  --report "$PWD/records.json" --replay-lock "$PWD/local-replay.lock"
python3 -IB cross.py
```

逐项 `--trust=0 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false` 及 `leanchecker -v`。本次 **214 个上游和 33 个本地模块全部重新编译、全部重新重放**，无复用的上游业务模块。检查日志中的两个多重集均为 247 项且各不重复。独立比对冻结源文件、研究原稿、声明表、直接依赖、逐项记录与公理。361 个互异常量含 106 个源码具名证明和 236 个定理常量。35 条无公理，20 条仅 `propext`，2 条仅 `Quot.sound`，4 条用这两项，300 条并用 `Classical.choice`。

|对象|SHA-256|
|---|---|
|33 个 Lean 源及 check.py 的文件名到摘要映射|`680a75cd4712044b552c6fbedf23f62b4fdeb81e912bfd1e1c28cb58c27c1a18`|
|214 个上游模块名到摘要映射|`1638221707500807afec187fceb082eab9210a8e939c55338a69fd353911b1d8`|
|`AUDIT.json`|`b2d1465b5cdc770dacc96543ce6b63ba129077680f86127e3367b4d1216744d8`|
|`DECLARATIONS.tsv`|`085d183f7cd57e6f5f0666baf8401f8343f8101ef4c51a41372de1c195aaa0e2`|
|独立 `records.json`|`f5ebc5eb9143f82314d17e183030018bf597aaa3b9d7d0310ccd37f85d74c657`|
|独立 `cross.py`|`ead86db2bf82e4d1c2b05ab1142d7363f4cb625f8df265fa8b37576758f8c293`|
|`ARTIFACTS.json`|`7be73d1452e229aedf826a17a0b5658975e18507e35435a2eadba24d88147de8`|
|`SEALED.json`|`d39fffe055adaab8af5ed37b1651528747a0532ca0d69ddb25af5e9917672ce9`|

前两项映射取按键排序的紧凑 JSON。末两项记录这次独立编译产生的文件，供后续逐项比对源与传递依赖后复用。

## 三、外部推论

任取满足费用界的时刻集，抽出**恰好** \(a\) 个高点，每个非零有向差的出现次数至多 \(3(H+1)\)。再把终点矛盾反用为剩余费用的必要下界。以下 `Outside.lean` 通过同选项编译、两条定理公理打印及模块重放，仅用三项标准公理。SHA-256 为 `5a0e5c96ed4480854b48efe543cbd1b2816bef5eed47af3a91fba11c83f47e8b`。

```lean
module
import Pools.Main

open MultiplicationBudget
open Pools Packing Scale Specialization AlgebraicBoundary CutRanks
namespace Outside

variable {T : Type} [Fintype T] [Nonempty T] {n r start' stop f count d h a m t : ℕ}
  {fees : ℕ → ℕ} {initial : ℕ → Finset ℕ} {states : ℕ → Finset ℕ → Prop}
  {x : T → ℕ} {p w ρ : ℝ} {U : Finset ℕ}

theorem exact_terminal (s : Scheme count f d h r a p w ρ)
    (order : start' ≤ stop) (gates : ∀ j ∈ U, start' ≤ j ∧ j < stop ∧ fees j ≤ f)
    (many : count ≤ U.card) (game : Branches n r fees initial states) (le : stop ≤ n)
    (src : ∀ i, x i ∈ initial start') (cap : ∀ i, atom x i ≤ p)
    (tail : ∀ i, atom (samples x (2^d)) i ≤ ρ) :
    ∃ D A, states stop D ∧ A ⊆ D ∧ (∀ z ∈ A, r < z) ∧ A.card = a ∧
      ∀ i j : ℕ, i ≠ j → (Packing.pairs A i j).card ≤ 3*(h+1) := by
  obtain ⟨_,path⟩ := timeline order gates
  obtain ⟨D,M,now,sub,high,big,clean⟩ := s.success path many game le src cap tail
  obtain ⟨A,ha,size⟩ := Finset.exists_subset_card_eq big
  have hm : ¬Repeated A (h+1) := fun he => clean (he.mono ha)
  exact ⟨D,A,now,ha.trans sub,fun z hz => high z (ha hz),size,controlled hm⟩

theorem remaining_budget (e : Efficient m r h t) (hit : NoIdentity m r)
    (slots : 4*count ≤ 3*first m h) (deep : budget h*t ≤ 2^d)
    (size : 2*a ≤ first m h)
    (s : Scheme count (allowance m h t) d n r a (initialBound m h) w (atomBound m h t)) :
    a^2 ≤ (totalCost m-r)*(1+3*(n+1)) := by
  by_contra! large
  exact blocked e slots deep size large s hit

end Outside
```
