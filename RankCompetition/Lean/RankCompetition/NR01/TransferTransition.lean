module

public import RankCompetition.NR01.TransferDistance

/-! Return to the original matrix. A single nonnegative linear
map sending the column factors to the normalized consecutive row
averages suffices. The map may be singular or nonsymmetric. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Real
open scoped Classical Matrix

namespace RankCompetition.NR01.Transfer
open RankCompetition.NR01.Odd Odd.Gon

variable {n r : ℕ}

lemma distance_symmetric (n : ℕ) : (distance n)ᵀ = distance n := by
  ext i j
  rw [Matrix.transpose_apply,distance,Matrix.of_apply,Matrix.of_apply,← neg_sub (ray i) (ray j),cos_neg]

theorem lower_distance_general (hn : 3 ≤ n)
    {B : Matrix (Fin n) (Fin r) ℝ} {M : Matrix (Fin r) (Fin r) ℝ}
    (hb : ∀ x i, 0 ≤ B x i) (hm : ∀ i j, 0 ≤ M i j)
    (he : distance n = B * M * Bᵀ) : prediction n ≤ r := by
  let T := (2:ℝ)⁻¹ • (M + Mᵀ)
  have ht : distance n = B * Mᵀ * Bᵀ := by
    have h := congrArg Matrix.transpose he
    rw [distance_symmetric,Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose] at h
    rwa [Matrix.mul_assoc]
  apply lower_distance hn hb (M := T)
  · intro i j
    simp [T,add_comm]
  · intro i j
    exact mul_nonneg (by norm_num : (0:ℝ) ≤ 2⁻¹) (add_nonneg (hm i j) (hm j i))
  unfold T
  rw [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_add,Matrix.add_mul,← he,← ht]
  ext i j
  rw [Matrix.smul_apply,Matrix.add_apply,smul_eq_mul]
  ring

def linearTransition (u : Fin n → Fin r → ℝ) (v : Fin r → Fin n → ℝ) :=
  ∃ M : Matrix (Fin r) (Fin r) ℝ, (∀ i j, 0 ≤ M i j) ∧
    ∀ i k, u (before i) k + u i k =
      2 * cos (theta n) * ∑ l, v l i * M l k

theorem lower_transition (hn : 3 ≤ n)
    {u : Fin n → Fin r → ℝ} {v : Fin r → Fin n → ℝ}
    (hv : ∀ i j, 0 ≤ v i j)
    (he : ∀ i j, slack n i j = ∑ k, u i k * v k j)
    (hl : linearTransition u v) : prediction n ≤ r := by
  obtain ⟨M,hM,ht⟩ := hl
  let B := (Matrix.of v)ᵀ
  apply lower_distance_general hn (B := B) (fun x i => hv i x) hM
  ext i j
  apply mul_left_cancel₀ (mul_pos (by norm_num : (0:ℝ) < 2) (Gon.cos_pos hn)).ne'
  rw [distance_slack,he,he,← sum_add_distrib,Matrix.mul_apply,mul_sum]
  apply sum_congr rfl
  intro k _
  rw [← add_mul,ht,Matrix.mul_apply,mul_assoc]
  rfl

end RankCompetition.NR01.Transfer
