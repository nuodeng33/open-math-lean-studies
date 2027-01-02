module

public import LogRank.KelvinMotion

/-! Free trajectories are closed under finite fixed real combinations. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Kelvin

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square Square.Fast Square.Fast.Brook

variable {I J : Type} [Fintype I] [Fintype J] {d k m n : ℕ}
    {M : Matrix I (I × I) ℝ} {β : I → ℕ} {F G : FieldOf I}
    {r T s t c ε : ℝ}

omit [Fintype I] [Fintype J] in
theorem warm_sum (β : I → ℕ) (c t : ℝ) (X : J → FieldOf I) (w : J → ℝ)
    (S : Finset J) :
    warm β c t (∑ j ∈ S, (w j:ℂ) • X j) =
      ∑ j ∈ S, (w j:ℂ) • warm β c t (X j) := by
  simp only [warm,Celsius.heat,Celsius.tint_sum,Celsius.tint_smul]

omit [Fintype J] in
private theorem op_sum {L : FieldOf I → FieldOf I} (hl : ConstantOp L)
    (X : J → FieldOf I) (hx : ∀ j, Within k (X j)) (w : J → ℝ) (S : Finset J) :
    L (∑ j ∈ S, (w j:ℂ) • X j) = ∑ j ∈ S, (w j:ℂ) • L (X j) := by
  induction S using Finset.induction_on with
  | empty =>
    have h := hl.scale (Within.zero (I := I) 0) 0
    simpa only [sum_empty,Complex.ofReal_zero,zero_smul] using h
  | @insert i S hi ih =>
    rw [sum_insert hi,sum_insert hi,hl.add ((hx i).smul _) (Within.sum _ (fun j _ =>
      (hx j).smul _)),ih,hl.scale (hx i)]

theorem drive_sum (M : Matrix I (I × I) ℝ) (d : ℕ) (r T : ℝ) (β : I → ℕ) (c t : ℝ)
    (X : J → FieldOf I) (hx : ∀ j, Within k (X j)) (w : J → ℝ) :
    drive M d r T β c t (∑ j, (w j:ℂ) • X j) =
      ∑ j, (w j:ℂ) • drive M d r T β c t (X j) := by
  simp only [drive,Driver.expand,raiseOne,op_sum (Driver.head_constant _) X hx w,
    Finset.mul_sum,Finset.smul_sum,mul_smul_comm]
  exact sum_comm

theorem free_sum {X : J → ℝ → FieldOf I} (hx : ∀ j, Free M d r T β c (X j))
    (hf : ∀ j t, Within k (X j t)) (w : J → ℝ) :
    Free M d r T β c (fun t => ∑ j, (w j:ℂ) • X j t) := by
  intro t
  have hu (j) : Within k (warm β c t (X j t)) := within_warm _ _ _ (hf _ _)
  simp only [warm_sum,drive_sum M d r T β c t _ hu w]
  apply Tangent.sum
  intro i _
  have he (Y : FieldOf I) : w i • Y = (w i:ℂ) • Y := by funext z; exact Complex.real_smul
  simpa only [he] using (hx i t).scale (w i)

end LogRank.Kelvin
