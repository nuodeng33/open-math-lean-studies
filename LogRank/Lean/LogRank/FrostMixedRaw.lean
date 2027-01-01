module

public import LogRank.FrostMixedBase

/-! The unsymmetrized test loses at most one hit per exceptional slot. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Frost

open Finset Real
open scoped Classical
open Matrix Jet Moment Compression

variable {H L Z : Type} {g : ℕ}

namespace Mix

variable [Fintype H] [Fintype L] [Fintype Z] {x y : H → ℝ} {w : L → ℝ}
    {Q : Matrix Z (H × L) ℝ} {μ : ℝ}

def letter (Q : Matrix Z (H × L) ℝ) (v : H → ℝ) (w : L → ℝ)
    (S : Finset (Fin g)) (i : Fin g) : Match.Letter H L Z → ℝ :=
  if i ∈ S then Sum.elim (Q *ᵥ Match.pair v w) (fun _ => 0)
    else Sum.elim (fun _ => 0) (Match.pair v w)

omit [Fintype Z] in
theorem read (Q : Matrix Z (H × L) ℝ) (x y : H → ℝ) (w : L → ℝ)
    (S T : Finset (Fin g)) (u : Fin g → Match.Letter H L Z) :
    Match.rawTest Q S u ⬝ᵥ mixed x y w T =
      ∏ i, letter Q (if i ∈ T then y else x) w S i (u i) := by
  let f (i : Fin g) (z : H × L) :=
    (if i ∈ S then Match.fire Q (u i) z else Match.pass (u i) z) *
      Match.pair (if i ∈ T then y else x) w z
  rw [dotProduct]
  simp only [Match.rawTest,mixed,← prod_mul_distrib]
  change (∑ z : Match.Words H L g, ∏ i, f i (z.1 i,z.2 i)) = _
  rw [Match.sum_products]
  refine prod_congr rfl fun i _ => ?_
  by_cases hi : i ∈ S
  · simpa only [f,letter,hi,ite_true] using Match.fire_pair Q (if i ∈ T then y else x) w (u i)
  simpa only [f,letter,hi,ite_false] using Match.pass_pair (if i ∈ T then y else x) w (u i)

theorem cost (Q : Matrix Z (H × L) ℝ) (v : H → ℝ) (w : L → ℝ)
    (S : Finset (Fin g)) (i : Fin g) :
    Match.mass (letter Q v w S i) =
      if i ∈ S then Match.mass (Q *ᵥ Match.pair v w) else Match.mass (Match.pair v w) := by
  rw [Match.mass,dotProduct,Fintype.sum_sum_type]
  by_cases hi : i ∈ S <;> simp [letter,hi,Match.mass,dotProduct]

theorem slot (hQ : Contractive Q) (hx : en x ≤ 1) (hy : en y ≤ 1) (hw : en w = 1)
    (hu : en (Q *ᵥ Compression.pair x w) ≤ μ) (S T : Finset (Fin g)) (i : Fin g) :
    Match.mass (letter Q (if i ∈ T then y else x) w S i) ≤
      if i ∈ S \ T then μ else 1 := by
  have h (v : H → ℝ) (hv : en v ≤ 1) : Match.mass (Match.pair v w) ≤ 1 := by
    rw [Match.mass_pair,show w ⬝ᵥ w = 1 from hw,mul_one]
    exact hv
  rw [cost]
  by_cases hs : i ∈ S <;> by_cases ht : i ∈ T <;>
    simp only [mem_sdiff,hs,ht,not_true_eq_false,not_false_eq_true,and_false,and_self,
      false_and,ite_false,ite_true]
  · exact (hQ _).trans (h y hy)
  · exact hu
  · exact h y hy
  exact h x hx

theorem raw (hQ : Contractive Q) (hx : en x ≤ 1) (hy : en y ≤ 1) (hw : en w = 1)
    (hu : en (Q *ᵥ Compression.pair x w) ≤ μ) (hμ : μ ≤ 1)
    {S : Finset (Fin g)} {p : ℕ} (hp : p ≤ S.card) (T : Finset (Fin g)) :
    Match.mass (fun u => Match.rawTest Q S u ⬝ᵥ mixed x y w T) ≤ μ^(p-T.card) := by
  simp_rw [read]
  rw [Match.mass_product (fun i => letter Q (if i ∈ T then y else x) w S i)]
  apply le_trans (b := ∏ i, if i ∈ S \ T then μ else 1)
  · exact prod_le_prod₀ (fun i _ => Match.mass_nonneg _) (fun i _ => slot hQ hx hy hw hu S T i)
  rw [prod_ite_mem,univ_inter,prod_const]
  apply pow_le_pow_of_le_one ((en_nn _).trans hu) hμ
  exact (Nat.sub_le_sub_right hp T.card).trans (le_card_sdiff _ _)

end Mix

end LogRank.Frost
