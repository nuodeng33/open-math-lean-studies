module

public import LogRank.TileIncrement
public import LogRank.TileHalf

/-! The cost of a parity restriction at one level is paid by the full change of price. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Tile

open Finset Real
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {n j k m : ℕ} {X Y G : Type} {L P : Submodule ℤ E} {x : X → E}

variable [FiniteDimensional ℝ E]

theorem Weak.price_drop (h : Weak L) (hp : P ≤ L) (j : ℕ) :
    (1/2:ℝ)^j * (price L (j+1) - price P (j+1)) ≤ totalPrice L - totalPrice P := by
  rw [le_sub_comm]
  apply ciSup_le
  intro m
  let r := max m (j+1)
  have ha : bill P m ≤ bill P r := by
    apply sum_le_sum_of_subset_of_nonneg (range_mono (le_max_left _ _))
    exact fun i _ _ => mul_nonneg (by positivity) (Weak.price_nn (h.down hp) _)
  have hb : (1/2:ℝ)^j * (price L (j+1) - price P (j+1)) ≤ bill L r - bill P r := by
    rw [bill, bill, ← sum_sub_distrib, mul_sub]
    apply single_le_sum (f := fun i => (1/2:ℝ)^i * price L (i+1) - (1/2:ℝ)^i * price P (i+1))
    · intro i _
      exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left (h.sub_price hp _) (by positivity))
    · exact mem_range.mpr (le_max_right m (j+1))
  linarith only [ha,hb,h.bill_total r]

theorem Weak.mod_price [AddCommGroup G] [Fintype G] (h : Weak L)
    (φ : L →+ G) (double : ∀ x : L, φ x = 0 → ∃ y : L, x = y+y)
    (hG : ∀ a : G, a+a=0) (U : AddSubgroup G)
    (hp : P ≤ L) (hu : ∀ v : L, (v:E) ∈ P → φ v ∈ U) (j : ℕ) :
    price P (j+1) ≤ price L j + log (Nat.card U) := by
  apply csSup_le (bids_exist P (j+1))
  rintro s ⟨n,b,hb,hl,rfl⟩
  let a : Fin n → L := fun i => ⟨b i,hp (hb i)⟩
  obtain ⟨c,hc,he⟩ := half φ double hG U a (fun i => hu (a i) (hb i)) hl
  change (2:ℝ)^n * mass (fun i => (c i:E)) ≤ Nat.card U * mass b at he
  have hc₀ := mass_pos hc
  have hc₁ := mass_pos hl
  have hU : 0 < (Nat.card U:ℝ) := by exact_mod_cast Nat.card_pos
  have hf := log_le_log (by positivity) he
  rw [log_mul (by positivity) hc₀.ne',log_pow,log_mul hU.ne' hc₁.ne'] at hf
  push_cast
  linarith only [hf,h.bid j (fun i => (c i).property) hc]

end LogRank.Tile
