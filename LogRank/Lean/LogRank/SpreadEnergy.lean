module

public import LogRank.SpreadDense
public import LogRank.ShiftFrame

/-! Restricting orthogonal sign rows to a subset of columns. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Spread

open Finset Real
open scoped Classical
variable {A B C D I G : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype I] [Fintype G]

open Matrix Module LogRankConjecture

omit [Fintype G] in
/-- Sum of squares on a real subspace restricted to actual columns.
This also gives the rank bound for any rectangular submatrix of a Walsh matrix. -/
theorem orthogonal_price (W : A → G → ℝ) {C L : Finset G} (hc : C ⊆ L)
    (hs : ∀ a z, W a z * W a z = 1)
    (ho : ∀ a b, a ≠ b → ∑ z ∈ L, W a z * W b z = 0)
    (U : Angle.Functions A) (hu : ∀ z ∈ C, (fun a => W a z) ∈ U) :
    Fintype.card A * C.card ≤ Module.finrank ℝ U * L.card := by
  obtain ⟨F⟩ := Angle.frameOfSpace U
  let w (z : G) (a : A) := W a z
  have he (a b : A) :
      ∑ z ∈ L, w z a * w z b = if a=b then (L.card:ℝ) else 0 := by
    by_cases h : a=b
    · subst b; simp [w,hs]
    rw [ite_eq_right h]
    exact ho a b h
  have hv (v : A → ℝ) : ∑ z ∈ L, (v ⬝ᵥ w z)^2 = (v ⬝ᵥ v) * L.card := by
    simp only [dotProduct,sq,Finset.sum_mul_sum]
    rw [sum_comm]
    rw [Finset.sum_mul]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
    simp only [mul_mul_mul_comm (v i) (w _ i),← Finset.mul_sum,he]
    simp
  have hr (a : A) : (C.card:ℝ) ≤ F.lev a * L.card := by
    have h := sum_le_sum_of_subset_of_nonneg (f := fun z => (F.op.col a ⬝ᵥ w z)^2)
      hc (fun _ _ _ => sq_nonneg _)
    rw [hv,F.len] at h
    apply le_trans _ h
    have e (z : G) (hz : z ∈ C) : (F.op.col a ⬝ᵥ w z)^2 = 1 := by
      rw [Translates.columns F (show w z ∈ U from hu z hz),sq]
      exact hs a z
    rw [sum_congr rfl e]
    simp
  have h := sum_le_sum (s := univ) fun a _ => hr a
  rw [sum_const,card_univ,nsmul_eq_mul,← Finset.sum_mul,F.sum] at h
  exact_mod_cast h

end LogRank.Spread
