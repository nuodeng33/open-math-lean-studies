module

public import LogRank.FoldGuide

/-! The operator norm pays for movement of the chosen direction. Only the regularization term pays for the number of its columns. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Fold

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square Grade Rounds
variable {X Y Z V I L H : Type} [Fintype Z] [Fintype V] [Fintype I] [Fintype L] [Fintype H]
    {d G j k r b B c : ℕ} {γ β D τ ξ S : ℝ}
    {w : Z → ℕ} {u : V → ℕ} {z : X → Z → ℝ} {z' : X → V → ℝ}
    {x : X} {K m n h l W a N t : ℕ}


open Drift (regularizer penalty coefficient)

theorem penalty_le {P : Matrix I I ℝ} {M : Matrix I H ℝ}
    (h : Shrink M (regularizer K) P) (A : Matrix I L ℝ) (C : Matrix H L ℝ) :
    penalty P A ≤ regularizer K * Angle.mass C + Angle.mass (A - M*C) := by
  have hx : (1:ℝ)^2 * regularizer K = (√(regularizer K))^2 := by
    rw [one_pow,one_mul,Real.sq_sqrt h.pos.le]
  obtain ⟨_,_,hle⟩ := Drift.minimizing h hx A
  simpa only [Drift.price,Real.sq_sqrt h.pos.le,one_pow,one_mul] using hle C

theorem mass_restrict {M : Matrix I H ℝ} (hm : Contractive M) (A : Matrix I L ℝ) :
    Angle.mass (Mᵀ * A) ≤ Angle.mass A :=
  ((cost_one hm.trans).frobenius _).trans_eq (one_mul _)

theorem penalty_transfer {P : Matrix I I ℝ} {F : Matrix I H ℝ}
    {M : Matrix Z I ℝ} {N : Matrix V H ℝ}
    {U R : Matrix Z V ℝ} {a t : ℝ}
    (h : Shrink F (regularizer K) P)
    (hm : Contractive M) (hn : Contractive N) (he : Mᵀ * U = F * Nᵀ)
    (hd : Angle.mass (R-U) ≤ a) (A : Matrix Z L ℝ) (C : Matrix V L ℝ)
    (ht : 0 ≤ t) (hc : Cost C t) :
    penalty P (Mᵀ * A) ≤ regularizer K * Angle.mass C +
      2 * (Angle.mass (A-R*C) + t*a) := by
  apply (penalty_le h _ (Nᵀ*C)).trans
  refine add_le_add (mul_le_mul_of_nonneg_left (mass_restrict hn C) h.pos.le) ?_
  have h₁ : Mᵀ * A - F * (Nᵀ * C) = Mᵀ * ((A - R*C) + (R-U)*C) := by
    rw [← Matrix.mul_assoc F,← he,Matrix.mul_assoc,Matrix.sub_mul,
      sub_add_sub_cancel,Matrix.mul_sub]
  rw [h₁]
  exact (mass_restrict hm _).trans ((Drift.mass_pair _ _).trans
    (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl ((hc.right_mul ht _).trans (mul_le_mul_of_nonneg_left hd ht)))
      zero_le_two))

theorem coefficient_nn (K d j : ℕ) : 0 ≤ coefficient K d j :=
  mul_nonneg (sq_nonneg _) (mul_nonneg
    (mul_nonneg (by norm_num) (sub_nonneg.mpr (one_le_pow₀ (by norm_num)))) (sq_nonneg _))

end LogRank.Fold
