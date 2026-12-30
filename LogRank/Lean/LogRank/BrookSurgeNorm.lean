module

public import LogRank.BrookAct
public import LogRank.BrookEmitScalar
public import LogRank.BrookGradWord
public import LogRank.BrookGradSquare
public import LogRank.BrookChainPrice

/-! Energy estimates with an arbitrary common polynomial factor. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Finset Real Matrix Jet Compression
open scoped Classical
variable {I J H : Type} [Fintype I] [Fintype J] [Fintype H] {d k m n : ℕ}

namespace SourceProof

def joint (d : ℕ) (X : J → FieldOf I) (F : FieldOf I) : ℝ :=
  vsq d (fun j => X j * F)

theorem joint_nn (d : ℕ) (X : J → FieldOf I) (F : FieldOf I) :
    0 ≤ joint d X F := vsq_nn _

theorem joint_add (d : ℕ) (X Y : J → FieldOf I) (F : FieldOf I) :
    joint d (fun j => X j + Y j) F ≤ 2 * (joint d X F + joint d Y F) := by
  unfold joint vsq
  rw [← sum_add_distrib, mul_sum]
  refine sum_le_sum fun j _ => ?_
  simp only [add_mul]
  exact sqMean_add_twice _ _ _

theorem scaled_sq (d : ℕ) (t : ℝ) (F : FieldOf I) :
    sqMean d ((t:ℂ) • F) = t^2 * sqMean d F := by
  rw [← bracket_self, bracket_smul_left, bracket_smul_right, bracket_self, sq, mul_assoc]

theorem joint_scaled {c : ℝ} {a : J → ℝ} (h : ∀ j, (a j)^2 ≤ c)
    (d : ℕ) (X : J → FieldOf I) (F : FieldOf I) :
    joint d (fun j => (a j:ℂ) • X j) F ≤ c * joint d X F := by
  rw [joint, joint, vsq, vsq, mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [smul_mul_assoc, scaled_sq]
  exact mul_le_mul_of_nonneg_right (h j) (sqMean_nn _)

theorem joint_matrix {A : Matrix H J ℝ} {a : ℝ} (ha : Cost A a) (d : ℕ)
    (X : J → FieldOf I) (F : FieldOf I) :
    joint d (fun o => ∑ j, (A o j:ℂ) • X j) F ≤ a * joint d X F := by
  simpa only [joint, vsq, sqMean, Finset.sum_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul,
    sum_mul, mul_assoc, applyC] using vsq_cost (N := d) ha (fun j => X j * F)

theorem joint_series (d m : ℕ) (F : FieldOf I) {A : ℝ} (ha : 0 ≤ A)
    (X : ℕ → J → FieldOf I) (hx : ∀ n, joint d (X n) F ≤ A / 4^n) :
    joint d (fun j => ∑ n ∈ range m, X n j) F ≤ 4*A := by
  induction m generalizing A X with
  | zero =>
    simp [joint, vsq, sqMean]
    positivity
  | succ m ih =>
    have h := ih (A := A/4) (by positivity) (fun n => X (n+1)) (fun n =>
      (hx (n+1)).trans_eq (by rw [pow_succ']; ring))
    simp_rw [sum_range_succ']
    refine (joint_add _ _ _ _).trans ?_
    have hz := hx 0
    rw [pow_zero, div_one] at hz
    linarith only [h,hz]

end SourceProof

end LogRank.Square.Fast.Brook
