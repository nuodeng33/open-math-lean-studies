module

public import LogRank.RetainedCells

/-! One threshold for all Boolean tables, including the sampled ones. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Rounds

open Finset Matrix Real Filter
variable {I X Y Z L : Type} {b n k d t m c r j : ℕ}

open Jet Compression
open scoped Classical
variable {V V' : Type} [Fintype Z] [Fintype I] [Fintype V] [Fintype V']
    {z : X → Z → ℝ} {z' : X → V → ℝ} {z'' : X → V' → ℝ}
    {T U : X → Finset Y}


set_option exponentiation.threshold 10000

def RoomFor (m b : ℕ) : Prop :=
  32 ≤ b ∧ m ≤ b ∧ Allow (m+1) 1 (m+1) b ∧ (lastLength (m+1) 1).factorial ≤ b ∧
    liftedSize (m+1) 1 (m+1) ≤ b ∧ work (m+1) 1 ≤ b

theorem eventually_room (m : ℕ) : ∀ᶠ b in atTop, RoomFor m b := by
  filter_upwards [eventually_ge_atTop 32,eventually_ge_atTop m,eventually_allow (m+1) 1 (m+1),
    eventually_ge_atTop (lastLength (m+1) 1).factorial,
    eventually_ge_atTop (liftedSize (m+1) 1 (m+1)),eventually_ge_atTop (work (m+1) 1)]
    with b hb hm ha hf hc hw
  exact ⟨hb,hm,ha,hf,hc,hw⟩

variable [Fintype X] [Fintype Y] {g : X → Y → Bool}

theorem uniform_rich [Nonempty Y] (h : RoomFor m b) (hr : (bitMatrix g).rank ≤ b^m) :
    Angle.Rich (b^1201) g := by
  obtain ⟨hb,_,ha,hf,hc,hw⟩ := h
  have hp : 2 ≤ b := by omega
  obtain ⟨V,inst,u,U,hU,hu⟩ := finish_charts hp hr ha
  exact rich hp (last_pos _ (by decide : 0 < 1)) hf hc hw hU hu

theorem uniform_protocol (h : RoomFor m b) (hr : (bitMatrix g).rank ≤ b^m) :
    Computes g (b^8500) := by
  have hb := h.1
  have hp : 2 ≤ b := by omega
  have hmin : 32 ≤ b^1201 := hb.trans (by
    simpa using Nat.pow_le_pow_right (by omega : 0 < b) (by decide : 1 ≤ 1201))
  apply Computes.weaken _ (cost_to_cap hp)
  apply Angle.rich_lists_protocol hmin (height_to_cap hp h.2.1 hr)
  intro l r
  exact Or.inl (uniform_rich h ((rank_pullInputs g l r).trans hr))

theorem all_caps : BelowPowers 8500 := by
  intro m
  filter_upwards [eventually_room m] with b hb
  exact fun X Y _ _ _ hr => uniform_protocol hb hr

theorem subpolynomial : Subpolynomial := below_powers all_caps

end LogRank.Rounds
