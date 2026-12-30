module

public import LogRank.WeightTollBase
public import LogRank.GradeExtension

/-! Old letters keep their weights. New letters pay at most one factor B in norm. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.WeightToll

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression Square Grade Rounds
variable {X Z : Type} {j d D k G B n m a : ℕ} {w : Z → ℕ} {c ε S γ β : ℝ}
    {z : X → Z → ℝ}

variable [Fintype Z]

theorem cost_step (hb : 2 ≤ B) (hG : 1 ≤ G)
    {A : X → Op Z d} {x : X} (ha : Angle.mass (A x) ≤ 1) :
    en (bill B G (Grade.next w G) (addLetters w G z A S x)) ≤
      en (bill B G w (z x)) + ((B:ℝ)*S)^2 := by
  rw [en_sum,Fintype.sum_sum_type]
  apply add_le_add
  · rw [en_sum]
    rfl
  have hm : ∑ t : Key Z d × Key Z d, (S * low w G ((A x).col t.1) t.2)^2 ≤ S^2 := by
    rw [Fintype.sum_prod_type]
    simp only [mul_pow,← Finset.mul_sum]
    apply mul_le_of_le_one_right (sq_nonneg S)
    rw [← Angle.mass_trans,Angle.mass_sum] at ha
    apply le_trans _ ha
    apply sum_le_sum
    intro p _
    simpa only [dotProduct,← sq,Matrix.col,transpose_apply] using low_short w G ((A x).col p)
  rw [mul_pow]
  apply le_trans _ (mul_le_mul_of_nonneg_left hm (sq_nonneg (B:ℝ)))
  rw [mul_sum]
  refine sum_le_sum fun ⟨p,i⟩ _ => ?_
  rw [bill,addLetters,mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀
    (zero_le_one.trans (one hb _ _)) (small hb (min_le_left _ _) hG) _) (sq_nonneg _)

omit [Fintype Z] in
theorem bond (B G : ℕ) (w : Z → ℕ) (x : Z → ℝ) (β : ℝ) :
    bill B G w (β • x) = β • bill B G w x := by
  funext i
  simp only [bill,Pi.smul_apply,smul_eq_mul,mul_left_comm]

theorem advance (hb : 2 ≤ B) (hG : 1 ≤ G)
    {R : X → Op Z d} {x : X} (hR : Angle.mass (R x) ≤ 1) :
    en (bill B G (Grade.next w G) (enlarge w G z γ β R S x)) ≤
      β^2 * en (bill B G w (z x)) + ((B:ℝ)*S)^2 := by
  have h := cost_step (w := w) (z := β • z) (S := S) hb hG
    ((probes_mass w G z γ β R x).trans hR)
  rw [Pi.smul_apply,bond,Square.en_factor] at h
  exact h

end LogRank.WeightToll
