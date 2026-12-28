module

public import LogRank.TwiceDamp
public import LogRank.TwiceObserve

/-! The one-factor correction and the term in which both slots are shared. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.PairTest

open Finset
open scoped Classical
variable {Z : Type} {d k s j : ℕ}

open Jet Matrix Square Compression Filter Topology
variable {X : Type} {m D : ℕ} {δ θ L R ε : ℝ}
variable [Fintype Z] {p v : Key Z d → ℝ}

theorem pair_abs {I : Type} [Fintype I] {x y : I → ℝ} {b : ℝ}
    (hb : 0 ≤ b) (h : en x * en y ≤ b^2) : |x ⬝ᵥ y| ≤ b := by
  exact abs_le_of_sq_le_sq ((Angle.cs _ _).trans h) hb

theorem correction_bound (hδ : 0 ≤ δ) (hδ' : 2*δ ≤ 1)
    (hp : en p ≤ 1) (hv : en v ≤ 1) :
    |dilate δ p ⬝ᵥ mix v v| ≤ 1 := by
  rw [mix,dotProduct_mulVec,← mulVec_transpose,transpose_transpose]
  apply pair_abs zero_le_one
  rw [one_pow,Square.en_pair]
  exact (mul_le_of_le_one_left (mul_nonneg (en_nn _) (en_nn _)) (cut_small hδ hδ' hp)).trans
    ((mul_le_of_le_one_left (en_nn _) hv).trans hv)

theorem square_bound (hδ : 0 ≤ δ) (hδ' : 2*δ ≤ 1)
    (hp : en p ≤ 1) (hv : en v ≤ 1)
    (ht : θ ≤ ε) (ha : 0 < θ)
    (h : |NilTest.quad (-θ) (dilate δ p) ⬝ᵥ mix v v| ≤ 2*ε) :
    concat (dilate δ p) (dilate δ p) ⬝ᵥ mix v v ≤ 3*ε := by
  have hh := h
  rw [NilTest.quad,add_dotProduct,smul_dotProduct,smul_eq_mul] at hh
  have he := (le_abs_self _).trans hh
  have hb := (le_abs_self _).trans (correction_bound hδ hδ' hp hv)
  linarith only [he,ht,mul_le_mul_of_nonneg_left hb ha.le]

theorem both_bound {I : Type} [Fintype I] {A B : Matrix I I ℝ}
    (hA : Angle.mass A ≤ 25) (hB : Angle.mass B ≤ (4*δ^2)^2) :
    |∑ i, ∑ j, B i j * (A * B * Aᵀ) i j| ≤ 400*δ^4 := by
  have h₁ := (mass_cost A).weaken hA
  have h₂ := ((h₁.transp (by norm_num)).right_mul (by norm_num) (A*B)).trans
    (mul_le_mul_of_nonneg_left (h₁.frobenius B) (by norm_num))
  let S (M : Matrix I I ℝ) := fun ij : I × I => M ij.1 ij.2
  have he (M : Matrix I I ℝ) : en (S M) = Angle.mass M := by
    simp only [en_sum,Angle.mass_sum,Fintype.sum_prod_type,S]
  have h : S B ⬝ᵥ S (A * B * Aᵀ) = ∑ i, ∑ j, B i j * (A * B * Aᵀ) i j :=
    Fintype.sum_prod_type _
  rw [← h]
  apply pair_abs (by positivity)
  rw [he,he]
  refine (mul_le_mul hB (h₂.trans (by gcongr : _ ≤ 25*(25*(4*δ^2)^2)))
    (Angle.mass_nn _) (sq_nonneg _)).trans_eq ?_
  ring

end LogRank.PairTest
