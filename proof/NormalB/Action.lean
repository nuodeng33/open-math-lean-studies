module

public import NormalB.Wire

/-! An explicit equivalence of all raw parameters inducing a variable shift followed by nonzero output scaling. -/
@[expose] public section
namespace MultiplicationBudget.NormalB
open Polynomial OrderedB
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 1800000

variable {K : Type} [Field K]

def action (h c : K) (hc : c ≠ 0) : Slots K ≃ Slots K :=
  dataEquiv.trans (((Data.translate h).trans (Data.scaling c hc)).trans dataEquiv.symm)

lemma action_value (h c : K) (hc : c ≠ 0) (w : Slots K) :
    raw (action h c hc w) = c • taylor h (raw w) := by
  change raw (write (Data.rescale c (Data.translate h (parse w)))) = _
  rw [write_value,Data.scaled_value,Data.translated_value,value_raw]

lemma action_g (h c : K) (hc : c ≠ 0) (w : Slots K) :
    action h c hc w 0 = w 0 + 4*h :=
  (Data.moved h (parse w)).chain.prev.prev.prev.base

lemma action_lead (h c : K) (hc : c ≠ 0) (w : Slots K) :
    action h c hc w 32 = c * w 32 := by
  rw [← (raw_top (action h c hc w)).1,action_value,smul_eq_C_mul,coeff_C_mul]
  have ht : (taylor h (raw w)).coeff 32 = (raw w).coeff 32 := by
    rcases (raw_height w).eq_or_lt with he|lt
    · rw [←he,coeff_taylor_natDegree,coeff_natDegree]
    rw [coeff_eq_zero_of_natDegree_lt ((natDegree_taylor (raw w) h).trans_lt lt),
      coeff_eq_zero_of_natDegree_lt lt]
  rw [ht,(raw_top _).1]

abbrev Solutions (p : K[X]) := {w : Slots K // raw w = p}

lemma shift_inj (h : K) : Function.Injective (taylor h) := by
  intro p q he
  have e := congrArg (taylor (-h)) he
  rwa [taylor_taylor,taylor_taylor,neg_add_cancel,taylor_zero,taylor_zero] at e

def matchFiber (p : K[X]) (h c : K) (hc : c ≠ 0) :
    Solutions p ≃ Solutions (c • taylor h p) := by
  refine Equiv.subtypeEquiv (action h c hc) (fun w => ?_)
  rw [action_value]
  exact ((smul_right_injective K[X] hc).comp (shift_inj h)).eq_iff.symm

end
end MultiplicationBudget.NormalB
