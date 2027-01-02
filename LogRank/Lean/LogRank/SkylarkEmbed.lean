module

public import LogRank.SkylarkBlend

/-! Lift the old readout and the residual separately, before adding the target with one marker. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Skylark

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square Square.Fast Square.Fast.Sobolev Fold
variable {Z V I : Type} [Fintype Z] [Fintype V] [Fintype I] {d s k m j n N : ℕ}
    {P H A B C : Op Z d} {f u v x a : Coef Z d} {L η ξ b r : ℝ}


theorem loss (e : Z ↪ V) {U : Op V d} {R : ℝ}
    (h : Cost ((inject d e)ᵀ * U - P * ((inject d e)ᵀ * U)) R) :
    Cost (U - Ivory.lift e P * U) R := by
  rw [Ivory.missing]
  simpa only [one_mul] using (cost_one (inject_short d e)).comp h zero_le_one

theorem lift_target (e : Z ↪ V) (hv : Jade.Target P η v) :
    Jade.Target (Ivory.lift e P) η (inject d e *ᵥ v) := by
  refine ⟨(inject_en e _).trans_le hv.small,rename e hv.symm,loss e ?_⟩
  rw [hankel_inject,← Matrix.mul_assoc,← Matrix.mul_assoc,unit_columns,Matrix.one_mul,
    ← Matrix.mul_assoc P,← Matrix.sub_mul]
  simpa only [mul_one] using hv.close.comp (cost_one (inject_short d e).trans) (sq_nonneg _)

omit [Fintype V] in
theorem old_zero (e : Z ↪ V) (v : Coef Z d) :
    (inject d e *ᵥ v) (empty V d) = v (empty Z d) :=
  inject_mulVec e v (empty Z d)

theorem forget_up (e : Z ↪ V) {w : Coef V d}
    (hw : (inject d e)ᵀ *ᵥ w = 0) :
    (inject d e)ᵀ *ᵥ (up V d *ᵥ w) = 0 := by
  rw [mulVec_mulVec,up_pull,← mulVec_mulVec,hw,mulVec_zero]

theorem small_down (w : Coef V d) : en w ≤ en (up V d *ᵥ w) := by
  have h : en (down V d *ᵥ up V d *ᵥ w) ≤ en (up V d *ᵥ w) := down_short _
  rwa [mulVec_mulVec,Sobolev.right,one_mulVec] at h

end LogRank.Skylark
