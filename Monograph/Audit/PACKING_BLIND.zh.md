# 第五章　分散初始分布与差值重复的独立复现

**第四关通过。** 复验范围为 `Packing` 的 35 个 Lean 源及其上游。对照研究提交 `084c682fdabdd61b3dacb44b6bfecb195a22f322` 的 [SHIFT-DISPERSION](../../MultiplicationBudget/general-degree/SHIFT-DISPERSION.md) 和 [PROB-PACK](../../MultiplicationBudget/general-degree/PROB-PACK.md) 式 (1)、第 2 节的可用门计数、第 5 节的终点矛盾。原文 SHA-256 依次为 `68f22593e1c0951cd2543fe93ebad6f7938b8eea0881a96eca377ff41db3ae58`、`1d7d10c4a60422fd9f09352e660a5304034136df9673c25d467fdb809177131b`。

## 一、量词和复算

取 \(T=\log_2m,\ H(m)=m^2+4m+1\)。`Scale.regime` 对任意实数 \(c<1\) 选一次 \(h\ge12\)，在 \(m\) 充分大时对所有 \(r\ge m^2-cm^2/T\) 给出同一组尺度条件。\(c\le0\) 也覆盖。`Scale.necessary` 再假设原模型不存在非零有理恒等式，取同一原始独立点、有效步数 \(n\le m\)、费用和可达状态。其 \(2(m-n)\le g=\lfloor m/h\rfloor\) 确保两个切口 \(p=m-2g,\ k=m-g\) 均存在。

1. `Scale.Efficient.source` 对选定的独立点用**原始** \(p\) 步时的枢轴表，取次数至少四的枢轴。窗口估计施加于全程序的损失及该表的子集。若贪心取组不足，完整选中的点和余下少量窗口覆盖所有点。`Groups` 将它与能量上界比较。所得低组大小 \(g\)，高组数 \((h+1)t\)，组大小 \(\lfloor m/(16h^2t)\rfloor\)，\(t=\lceil T/(16h^2)\rceil\)。任意相邻两组按顺序分开，倍率超过 \(2^{16h+3}\)。同组内各点大小无额外要求。
2. 有限均匀标签分别携带高组号、低组元素、高组元素和一枚公平硬币。`atom` 是等式示性函数的平均，`samples x L` 的样本空间为全部映射 `Fin L → ι`，对应 \(L\) 次独立抽样。`small_ball` 通过循环群上的特征标核得到 \((3/4)^L+(4/g)(2/Q)^{(h+1)t}\) 的最大原子上界，其中 \(Q=2^{16h+1}\)。使用整数相等蕴含模相等即可。`kernel_mean` 对每个高组逐次乘 \(2/Q\)，条件是前一段频率支撑小于非零间距且移位后仍小于模数，两项分别需要检查。这里的有限傅里叶证明替代了原稿的二项计数证明。
3. `Scale.Law.powers` 把有限估计化为逐点上界 \(32h/m\) 和 \(m^{-2-3/(4h)}\)，后一式对一切 \(L\ge C_hT\) 同时成立。`Scale.shift_dispersion` 给出供首项证明直接使用的预算版本。原稿单独引理允许指定独立点和任意充分小的 \(\gamma\)，相应的 `RawDispersion` 另行复验。`Scale.enough` 在 \([p,k)\) 上给出至少 \(3g/4\) 个可用步，\(n<m\) 时仍按原预算取切口。
4. `Repeated A J` 要求由 `Fin J × Bool` 到 \(A\) 的单射，且任两有向差用交叉求和判等。因此各端点全部不同，方向一致，差非零。固定非零差时删掉一条边两端至多删三条边。`matching` 用归纳证明 \(3J\) 条边足够。取 \(|A|\) 中任意 \(u\) 个点作为 \(S\)。若无重复，`drop` 由加法能量和 Cauchy 不等式得 \(u^2\le (1+3J)|S+B|\)，其中 \(B\) 是切口允许的乘子枢轴集，\(|B|\ge u\)。\(A\) 的元素严格超过 \(r\)，故 \(S+B\) 也全在该界以外。`Scale.unavoidable` 对每个可达终点和每个这样的 \(A\) 得到
   \[
     u\le|A|,\quad 2u\le g,\quad (H(m)-r)(1+3J)<u^2
       \ \Longrightarrow\ \mathrm{Repeated}(A,J).
   \]
   前提中未要求特化后的程序仍然给出独立输出。随机制造高次集合及完整极限由后续包另证。

## 二、清洁重建和外部使用

在独立目录复制源码，沿用已核验的 `Legacy4371` 核心。Lean 4.37.1 `6be762c4573d467cf3159beda61a8e74cc269a36`，mathlib `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`。

```bash
export LEAN_NUM_THREADS=1
python3 -IB Packing/check.py --core-build "$CORE" --build-dir "$PWD/checked" \
  --report "$PWD/records.json" --replay-lock "$PWD/local-replay.lock"
```

以 `--trust=0 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false` 复编并逐个 `leanchecker -v`。复算日志多重集，无重漏。180 项上游含 24 个 BudgetAsymptotics、11 个 Connections、20 个 CutRanks、29 个 ReverseBounds、22 个 Specialization、43 个 TaperedConstruction、31 个 Variations。连本包合计 215 次复编与 215 次重放。独立核对声明表的名称、行号、直接依赖和公理。本包 398 个互异常量，含 321 个定理常量、154 个源码具名证明。28 项无公理，30 项仅 `propext`，4 项仅 `propext` 与 `Quot.sound`，336 项用三项标准公理。

|对象|SHA-256|
|---|---|
|35 个 Lean 源和 check.py 的文件名到摘要映射|`236af74484f98968877f9588e6914d7dab520bd991c0c796bedfcb884d087135`|
|180 个上游模块名到摘要映射|`ad5da810fbceffac87b49e0bcccc231dc647c30133a2721706bbb9d3202d2978`|
|`AUDIT.json`|`18447bb3627eb1e6e1e99cb7f08d34b235fd477ce0837c95b1d9851b0c927bcc`|
|`DECLARATIONS.tsv`|`7da55640912d44aea037fb723d856407fcfe88bb6a2ed48c659532cdf5e058be`|
|独立生成的逐项记录|`94b34a88d0b8970342e93a16a8e1e2824d1919a1829892388f0cd00fcbf8af54`|

映射按键排序取无空格紧凑 JSON。外部测试在 \(c=3/4\) 时联合使用分散界、步数界与切口不等式。若高次子集 \(A\) 的二项和在交换次序外唯一，且 \(2|A|\le g\)，则 \(|A|^2\le7(H(m)-r)\)。此处直接取 \(J=2\)，用端点单射排除两条同差的边。下方 `Outside.lean` 以同一组选项通过编译、公理打印和重放，两条定理仅用三项标准公理。文件 SHA-256 为 `afbc3f376b9313bb46bab564578e50343a7042cad1464f5addf90c2cf78528db`。

```lean
module
import Packing.PowerLaw
import Packing.Ready

open MultiplicationBudget
open Packing Scale Filter SecondTerm AlgebraicBoundary
namespace Outside

def StrictSums (A : Finset ℕ) :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a+b=c+d → a=c ∨ a=d

theorem no_repeat {A : Finset ℕ} (h : StrictSums A) : ¬ Repeated A 2 := by
  rintro ⟨f,hf,mem,eq⟩
  rcases h _ (mem _) _ (mem _) _ (mem _) _ (mem _) (eq 0 1) with he|he
  · exact (by decide : ((0:Fin 2),false) ≠ (0,true)) (hf he)
  exact (by decide : ((0:Fin 2),false) ≠ (1,false)) (hf he)

theorem dispersed_and_sidon :
    ∃ h : ℕ, 12 ≤ h ∧ 0 < exponent h ∧ ∀ᶠ m : ℕ in atTop,
      ∀ r : ℕ, (m:ℝ)^2 - (3/4)*(m:ℝ)^2/T m ≤ r → NoIdentity m r →
      let t := cycles m h
      Nonempty (Outcomes m h t) ∧
      ∃ (n : ℕ) (fees : ℕ → ℕ) (initial : ℕ → Finset ℕ)
        (states : ℕ → Finset ℕ → Prop) (x : Outcomes m h t → ℕ),
        Specialization.Branches n r fees initial states ∧
        3*first m h ≤ 4*(available m h t fees).card ∧
        (∀ i, x i ∈ initial (start m h) ∧ 4 ≤ x i) ∧
        (∀ a, atom x a ≤ 32*h/(m:ℝ)) ∧
        (∀ L : ℕ, (budget h:ℝ)*T m ≤ L → ∀ a, atom (samples x L) a ≤ (m:ℝ)^(-(2+exponent h))) ∧
        ∀ D A, states (cut m h) D → A ⊆ D → (∀ a ∈ A, r < a) →
          StrictSums A → 2*A.card ≤ first m h → A.card^2 ≤ (CutRanks.totalCost m-r)*7 := by
  obtain ⟨h,ht,tail⟩ := regime (show (3:ℝ)/4 < 1 by norm_num)
  have ph : 0 < h := by omega
  refine ⟨h,ht,exponent_pos ph,?_⟩
  filter_upwards [tail,short_clock ph] with m hm clk
  intro r hr hit
  have e := hm r hr
  obtain ⟨ne,n,fees,i,s,x,hn,later,paid,b,hx⟩ := Scale.necessary e hit
  obtain ⟨small,spread⟩ := hx.powers e clk
  refine ⟨ne,n,fees,i,s,x,b,enough e hn later paid,
    fun j => Finset.mem_filter.mp (hx.supported j),small,spread,?_⟩
  intro D A hD le high uniq fits
  by_contra! large
  exact no_repeat uniq (unavoidable e hn later paid b hD le high le_rfl fits large)

end Outside
```
