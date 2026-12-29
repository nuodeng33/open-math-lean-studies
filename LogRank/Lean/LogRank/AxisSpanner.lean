module

public import LogRank.BoardFamily
public import LogRank.ScoreSpan
public import LogRank.LinearApprox

/-! Maximum-volume interpolation of a finite matrix with bounded coefficients, including rank zero. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Axis

open Finset Matrix Module Switchboard LogRankConjecture
open scoped Classical
variable {X Y Z A B I J : Type} {s q a b c d h k m n r p : ℕ}


theorem bounded_rows [Fintype X] [Fintype Y] (M : Matrix X Y ℝ) :
    ∃ (b : Fin M.rank → X) (u : X → Fin M.rank → ℝ),
      (∀ x i, |u x i| ≤ 1) ∧ ∀ x y, ∑ i, u x i * M (b i) y = M x y := by
  obtain ⟨c,b,he,hp,hm⟩ := Scores.largest M
  let T := M.submatrix b c
  let z := fun x j => M x (c j)
  let u := fun x i => (T.updateRow i (z x)).det / T.det
  have hn : 0 < |T.det| := hp
  refine ⟨b,u,fun x i => ?_,fun x y => ?_⟩
  · have hv : T.updateRow i (z x) = M.submatrix (Function.update b i x) c := by
      ext j k
      by_cases hj : j = i <;> simp [T,z,Matrix.updateRow_apply,hj]
    unfold u
    rw [abs_div,hv]
    exact div_le_one_of_le₀ (hm _) hn.le
  obtain ⟨D,hD⟩ := Scores.column_read M c he y
  have h₁ : D (z x) = M x y := hD x
  have h₂ i : D (T i) = M (b i) y := hD _
  have ht : T.det * M x y = ∑ i, (T.updateRow i (z x)).det * M (b i) y := by
    simpa only [h₁,h₂] using Scores.cramer_sum T (z x) D
  unfold u
  simp only [div_mul_eq_mul_div,← sum_div,← ht]
  exact mul_div_cancel_left₀ _ (abs_pos.mp hn)

theorem bounded_cols [Fintype X] [Fintype Y] (M : Matrix X Y ℝ) :
    ∃ (b : Fin M.rank → Y) (u : Y → Fin M.rank → ℝ),
      (∀ y i, |u y i| ≤ 1) ∧ ∀ x y, ∑ i, u y i * M x (b i) = M x y := by
  have h := bounded_rows Mᵀ
  rw [rank_transpose] at h
  obtain ⟨b,u,hv,he⟩ := h
  exact ⟨b,u,hv,fun x y => he y x⟩

end LogRank.Axis
