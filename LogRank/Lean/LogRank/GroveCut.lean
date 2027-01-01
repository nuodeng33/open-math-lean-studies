module

public import LogRank.GroveStep

/-! A single retained set for every remaining choice of witness. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Grove

open Finset Real
open scoped Classical
open Matrix Moment Compression Canopy
variable {H J X Y Z I : Type} [Fintype H] [Fintype J] [Fintype Z]
  {U V : Finset X} {T : Finset Y} {x : X → H → ℝ} {η ε L c : ℝ}
  {s : Finset I} {v : I → H → ℝ} {m n k b r : ℕ}


theorem cut {P : Finset X → (H → ℝ) → Prop} (hp : Cuts U ε η P)
    (hm : ∀ V ⊆ U, ∀ W ⊆ V, ∀ u, P W u → P V u)
    (he : 0 ≤ ε) (ha : 0 ≤ η) (hb : 0 < b) (Q : Matrix Z H ℝ) :
    ∃ V ⊆ U, (U.card:ℝ) - V.card ≤ b * ε ∧
      ∀ u, P V u → test Q u ≤ (1/(b:ℝ) + η) * Angle.mass Q := by
  by_contra! h
  obtain ⟨V,w,hs⟩ := grow hp hm h he (le_refl b)
  have h₁ (i) (hi : i ∈ range b) : en (w i) ≤ 1 := hs.unit _ (mem_range.mp hi)
  have h₂ (i) (hi : i ∈ range b) (j) (hj : j ∈ range b) (hij : i ≠ j) :
      |w i ⬝ᵥ w j| ≤ η := by
    rcases lt_or_gt_of_ne hij with h'|h'
    · rw [dotProduct_comm]
      exact hs.pair _ (mem_range.mp hj) _ h'
    exact hs.pair _ (mem_range.mp hi) _ h'
  have h₃ := energy h₁ ha h₂ Q
  have hl := sum_lt_sum_of_nonempty (s := range b) (nonempty_range_iff.mpr hb.ne')
    (fun i hi => hs.bad i (mem_range.mp hi))
  have ht := hl.trans_le h₃
  rw [card_range,sum_const,card_range,nsmul_eq_mul,← mul_assoc,
    mul_add,mul_one_div,div_self (by positivity : (b:ℝ) ≠ 0)] at ht
  exact lt_irrefl _ ht

end LogRank.Grove
