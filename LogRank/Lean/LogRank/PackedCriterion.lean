module

public import LogRank.PackedAlternative

/-! An exact obstruction characterization for the original total
Boolean problem. No existence or nonexistence assertion about the
obstructing family is assumed. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Correlation

open LogRank.Positive

theorem family_of_failure (hn : ¬ Claim) : Family := by
  intro A p
  by_contra h
  apply hn
  apply Sparse.PolyEdits.claim
  let B := 2^49*(A+1)^14
  let q := (p+1)*14
  refine ⟨B,q,fun R => ?_⟩
  let H := quota A p R
  have hp := (quota_size A p R).1
  have ht : total R H ≤ B*height R^q := by
    apply (price_bound hp).trans_eq
    unfold B q quota
    rw [mul_pow,← pow_mul,Nat.mul_assoc]
  have he : 2 ≤ B*height R^q := by
    have hb : 2 ≤ B := (show 2 ≤ 2^49 by decide).trans
      (Nat.le_mul_of_pos_right _ (pow_pos (Nat.succ_pos _) _))
    exact hb.trans (Nat.le_mul_of_pos_right _ (pow_pos (height_pos _) _))
  refine ⟨total R H,1,2,by decide,le_rfl,ht,by omega,he,?_⟩
  intro X Y _ _ f hr hf
  apply (alternative hr hf hp).resolve_right
  rintro ⟨S,T,hh⟩
  have hu : (bitMatrix (block f S T)).rank ≤ R :=
    (rank_pullInputs f (Subtype.val : ↥S → X) (Subtype.val : ↥T → Y)).trans hf
  have hm : A*height (bitMatrix (block f S T)).rank^p ≤ H :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (height_mono hu) _)).trans
      (Nat.le_of_succ_le (quota_size A p R).2)
  exact h ⟨↥S,↥T,inferInstance,inferInstance,block f S T,H,hm,hh⟩

theorem not_claim_iff_packed : ¬ Claim ↔ Family :=
  ⟨family_of_failure,fun h => not_claim_iff_joint.mpr h.joint⟩

end LogRank.Correlation
