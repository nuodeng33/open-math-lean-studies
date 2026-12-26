module

public import RankCompetition.NR01.TransferThreeFactors

/-! The half squared chord-distance matrix is the positive
average of consecutive slacks after normalization. Its symmetric
nonnegative trifactorizations obey the proposed polygon threshold. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Real
open scoped Classical Matrix

namespace RankCompetition.NR01.Transfer
open RankCompetition.NR01.Odd Odd.Gon

variable {n r : ℕ}

def distance (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => 1 - cos (ray i - ray j)

lemma distance_diag (i : Fin n) : distance n i i = 0 := by
  simp [distance]

lemma distance_squared (i j : Fin n) :
    2 * distance n i j = ((root i).re - (root j).re)^2 + ((root i).im - (root j).im)^2 := by
  rw [distance,Matrix.of_apply,cos_sub,root_re,root_re,root_im,root_im]
  linear_combination -Real.cos_sq_add_sin_sq (ray i) - Real.cos_sq_add_sin_sq (ray j)

lemma distance_positive (i j : Fin n) (hne : i ≠ j) : 0 < distance n i j := by
  have hp := distance_squared i j
  have hh : 0 ≤ 2 * distance n i j := by rw [hp]; positivity
  by_contra! h
  have he : ((root i).re - (root j).re)^2 + ((root i).im - (root j).im)^2 = 0 := by linarith
  obtain ⟨h₁,h₂⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp he
  exact hne (root_inj n (Complex.ext (sub_eq_zero.mp (sq_eq_zero_iff.mp h₁))
    (sub_eq_zero.mp (sq_eq_zero_iff.mp h₂))))

lemma distance_rank (n : ℕ) : (distance n).rank ≤ 3 := by
  let A : Matrix (Fin n) (Fin 3) ℝ := Matrix.of fun i => ![1,-cos (ray i),-sin (ray i)]
  let B : Matrix (Fin 3) (Fin n) ℝ := Matrix.of fun k j => ![1,cos (ray j),sin (ray j)] k
  have he : distance n = A * B := by
    ext i j
    simp [distance,Matrix.mul_apply,A,B,Fin.sum_univ_succ,Real.cos_sub]
    ring
  rw [he]
  simpa using (Matrix.rank_mul_le_left A B).trans (Matrix.rank_le_card_width A)

lemma distance_slack (i j : Fin n) :
    2 * cos (theta n) * distance n i j = slack n (before i) j + slack n i j := by
  rw [(incident_angles i j).1,(incident_angles i j).2,distance,Matrix.of_apply,
    cos_add,cos_sub (ray j - ray i) (theta n),cos_sub (ray j),cos_sub (ray i)]
  ring

theorem lower_distance (hn : 3 ≤ n)
    {B : Matrix (Fin n) (Fin r) ℝ} {M : Matrix (Fin r) (Fin r) ℝ}
    (hb : ∀ x i, 0 ≤ B x i) (hs : ∀ i j, M i j = M j i) (hm : ∀ i j, 0 ≤ M i j)
    (he : distance n = B * M * Bᵀ) : prediction n ≤ r := by
  have h := Coupling.symmetric_bound hb hs hm he distance_diag distance_positive (distance_rank n)
  rw [Fintype.card_fin,Fintype.card_fin] at h
  exact prediction_of_capacity hn h

end RankCompetition.NR01.Transfer
