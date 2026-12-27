module

public import TR03.HardFrame
public import TR03.ReweightMinors
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Removing the part of a weight matrix used by free columns. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TR03.Hard
open Matrix Finset
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

structure Weight (D : Sq ι) : Prop where
  pos : D.PosSemidef
  cap : (1 - D).PosSemidef
  factor : ∃ L : Sq ι, Lᵀ = L ∧ D = L*L

omit [DecidableEq κ] in
theorem column_project {Q : Sq κ} (hq : Projection Q) (X : Matrix ι κ ℝ) :
    ∃ T : Sq ι, Projection T ∧ T.trace ≤ Q.trace ∧ T * (X*Q) = X*Q := by
  obtain ⟨T,ht,he,hr⟩ := support_projector (isHermitian_mul_conjTranspose_self (X*Q))
  refine ⟨T,ht,?_,?_⟩
  · rw [hr,Reweight.trace_rank hq]
    exact_mod_cast (rank_mul_le_left (X*Q) (X*Q)ᴴ).trans (rank_mul_le_right X Q)
  · have hz : (T-1) * (X*Q) = 0 :=
      (mul_self_mul_conjTranspose_eq_zero (X*Q) (T-1)).mp (by
        rw [Matrix.sub_mul,he,Matrix.one_mul,sub_self])
    rwa [Matrix.sub_mul,Matrix.one_mul,sub_eq_zero] at hz

omit [DecidableEq κ] in
theorem clip {D : Sq ι} (hd : Weight D) {Q : Sq κ} (hq : Projection Q)
    (Z : Matrix ι κ ℝ) :
    ∃ F : Sq ι, F.PosSemidef ∧ (D-F).PosSemidef ∧ (1-F).PosSemidef ∧
      D.trace - Q.trace ≤ F.trace ∧ F * (Z * Q) = 0 := by
  obtain ⟨L,hL,hD⟩ := hd.factor
  obtain ⟨T,ht,hr,he⟩ := column_project hq (L*Z)
  let F := L * (1-T) * L
  have hf : F = D - L*T*L := by
    rw [hD];unfold F
    rw [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul]
  have hg : (D-F).PosSemidef := by
    rw [hf,sub_sub_cancel]
    simpa only [hL] using compress_psd ht.psd L
  refine ⟨F,by simpa only [F,hL] using compress_psd ht.compl.psd L,hg,?_,?_,?_⟩
  · simpa only [sub_add_sub_cancel] using hd.cap.add hg
  · have hh := trace_pos_prod ht.psd hd.cap
    rw [Matrix.mul_sub,Matrix.mul_one,trace_sub,sub_nonneg] at hh
    rw [hf,trace_sub,trace_mul_cycle,← hD,trace_mul_comm D T]
    exact sub_le_sub_left (hh.trans hr) _
  · rw [hf,hD,Matrix.sub_mul,Matrix.mul_assoc (L*T),← Matrix.mul_assoc L Z,
      Matrix.mul_assoc L T,he,Matrix.mul_assoc L L,Matrix.mul_assoc L Z,sub_self]

end TR03.Hard
