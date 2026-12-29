module

public import LogRank.PairMomentCross

/-! Trace–Frobenius interpolation through the positive square root, without full-rank assumptions on either factor. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.PairBlock

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real Moment JointPick PairLaw PairBand PairMoment
variable {a b c p δ ε t α β μ : ℝ}

variable [Fintype X] [Fintype Y] [Fintype Z] [Fintype I] [Fintype J]

theorem moment_three {P : Matrix X X ℝ} (h : P.PosSemidef) :
    (mass P)^2 ≤ P.trace * ((P*P)*P).trace := by
  obtain ⟨U,hu,he⟩ := root_exists h
  have hv := trace_cauchy (P*U) U
  rw [sym hu,Matrix.mul_assoc,he,mass,mass,transpose_mul,sym hu,sym h,Matrix.mul_assoc,
    ← Matrix.mul_assoc U U,he,mul_comm,← Matrix.mul_assoc] at hv
  rw [mass,sym h]
  exact hv

theorem interpolation (W : Matrix X Y ℝ) :
    (mass W)^3 ≤ nuclear W ^ 2 * mass (W*Wᵀ) := by
  have hh : (W*Wᵀ).PosSemidef := by
    simpa only [transpose_transpose] using transpose_pos Wᵀ
  let P := Classical.choose (root_exists hh)
  have hp : P.PosSemidef := (Classical.choose_spec (root_exists hh)).1
  have he : P*P = W*Wᵀ := (Classical.choose_spec (root_exists hh)).2
  have hm : mass P = mass W := by rw [mass,sym hp,he,mass]
  have ht : ((P*P)*P).trace^2 ≤ mass (W*Wᵀ) * mass W := by
    simpa only [sym hp,he,hm] using trace_cauchy (P*P) P
  have hx := pow_le_pow_left₀ (sq_nonneg _) (moment_three hp) 2
  rw [hm,mul_pow] at hx
  rcases (mass_nn W).eq_or_lt with h|h
  · rw [← h,zero_pow (by decide : 3 ≠ 0)]
    exact mul_nonneg (sq_nonneg _) (mass_nn _)
  apply le_of_mul_le_mul_right _ h
  change _ ≤ P.trace^2*mass _*mass W
  rw [mul_assoc (P.trace^2),← pow_succ]
  have h₀ := hx.trans (mul_le_mul_of_nonneg_left ht (sq_nonneg _))
  rw [← pow_mul] at h₀
  exact h₀

theorem factored (A : Matrix X Z ℝ) (B : Matrix Y Z ℝ) {W : Matrix X Y ℝ}
    (h : W = A*Bᵀ) :
    (mass W)^3 ≤ mass A * mass B * mass (W*Wᵀ) := by
  subst W
  apply (interpolation _).trans
  exact mul_le_mul_of_nonneg_right ((nuclear_charge _ _).trans_eq (by rw [mass_trans B]))
    (mass_nn _)

end LogRank.PairBlock
