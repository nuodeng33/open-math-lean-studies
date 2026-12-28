module

public import LogRank.GapRows

/-! The shrink equation on the input singleton direction. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Gap

open Finset Matrix Moment Compression Exchange
open scoped Classical
variable {A I J V O : Type} [Fintype A] [Fintype I] [Fintype J] [Fintype V] [Fintype O]
    {δ : ℝ}

open Jet Square
variable {t : ℝ}

theorem shrink_column {H P : Matrix I I ℝ} {x : I → ℝ} (g : Shrink H t P)
    (w : I) (a : ℝ) (ha : H *ᵥ (Hᵀ *ᵥ x) = a • x) :
    (t+a) * (P *ᵥ x) w = a * x w := by
  have he := congrArg (fun M : Matrix I I ℝ => M *ᵥ x) (shrink_reverse g)
  rw [← mulVec_mulVec,← mulVec_mulVec,ha,sub_mulVec,one_mulVec,mulVec_smul,smul_mulVec] at he
  have hz := congrFun he w
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at hz
  linarith only [hz]

theorem degree_one_eigen (l : ℕ) (i : Bool) :
    let H := hankel (vector l)
    let u : W → ℝ := Pi.single (atom i) 1
    H *ᵥ (Hᵀ *ᵥ u) = (coef l i)^2 • u := by
  dsimp only
  rw [mulVec_single_one]
  ext w
  change (∑ z, hankel (vector l) w z * hankel (vector l) (atom i) z) = _
  simp only [vec_row,mul_ite,mul_zero,sum_ite_eq',mem_univ,ite_true,vec_col,
    Pi.smul_apply,smul_eq_mul,Pi.single_apply]
  split <;> ring

end LogRank.Gap
