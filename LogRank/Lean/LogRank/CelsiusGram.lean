module

public import LogRank.CelsiusMean
public import LogRank.MicaShift
public import LogRank.DiagonalSuccess

/-! Heat preserves the order of finite Gram matrices and increases their squared Frobenius norm. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Celsius

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square Square.Fast Square.Fast.Brook

variable {I J : Type} [Fintype I] [Fintype J] {d k m n : ℕ}
    {F G : FieldOf I} {a b g : I → ℝ} {ρ : ℝ}

def gram (d : ℕ) (X : J → FieldOf I) : Matrix J J ℝ :=
  Matrix.of fun i j => bracket d (X i) (X j)

def combine (X : J → FieldOf I) (v : J → ℝ) : FieldOf I := ∑ j, (v j:ℂ) • X j

omit [Fintype J] in
theorem gram_symm (d : ℕ) (X : J → FieldOf I) : (gram d X)ᵀ = gram d X := by
  ext i j
  exact bracket_symm _ _ _

theorem gram_eval (d : ℕ) (X : J → FieldOf I) (v : J → ℝ) :
    v ⬝ᵥ gram d X *ᵥ v = sqMean d (combine X v) := by
  rw [← bracket_self,combine,bracket_sum_left]
  simp only [gram,dotProduct,mulVec,Matrix.of_apply,bracket_smul_left,
    bracket_sum_right,bracket_smul_right,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem gram_psd (d : ℕ) (X : J → FieldOf I) : (gram d X).PosSemidef := by
  apply Mica.psd_of (gram_symm d X)
  intro v
  rw [gram_eval]
  exact sqMean_nn _

theorem gram_gain {X : J → FieldOf I} (hx : ∀ j, Within k (X j)) (hk : k ≤ d)
    (ha : ∀ i, 1 ≤ a i) :
    (gram d (fun j => tintField a (X j)) - gram d X).PosSemidef := by
  apply Mica.psd_of (by rw [transpose_sub,gram_symm,gram_symm])
  intro v
  have hv : Within k (combine X v) := Within.sum _ fun i _ => (hx i).smul _
  have he : combine (fun j => tintField a (X j)) v = tintField a (combine X v) := by
    simp only [combine,tint_sum,tint_smul]
  rw [sub_mulVec,dotProduct_sub,sub_nonneg,gram_eval,gram_eval,he]
  exact tint_gain hv hk ha

theorem gram_mass (d : ℕ) (X : J → FieldOf I) :
    (gram d X * gram d X).trace = ∑ i, ∑ j, (bracket d (X i) (X j))^2 := by
  rw [show gram d X * gram d X = gram d X * (gram d X)ᵀ by rw [gram_symm]]
  exact Angle.mass_sum (gram d X)

theorem gram_sum {X : J → FieldOf I} (hx : ∀ j, Within k (X j)) (hk : k ≤ d)
    (ha : ∀ i, 1 ≤ a i) :
    (∑ i, ∑ j, (bracket d (X i) (X j))^2) ≤
     ∑ i, ∑ j, (bracket d (tintField a (X i)) (tintField a (X j)))^2 := by
  let Y := fun j => tintField a (X j)
  have hl := Angle.trace_mixed ((gram_psd d Y).add (gram_psd d X)) (gram_gain hx hk ha)
  change 0 ≤ ((gram d Y + gram d X) * (gram d Y - gram d X)).trace at hl
  rw [Matrix.add_mul,Matrix.mul_sub,Matrix.mul_sub,trace_add,trace_sub,trace_sub,
    trace_mul_comm (gram d X) (gram d Y),gram_mass,gram_mass] at hl
  change _ ≤ ∑ i, ∑ j, (bracket d (Y i) (Y j))^2
  linarith only [hl]

end LogRank.Celsius
