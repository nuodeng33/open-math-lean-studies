import BRawWire
open Polynomial
namespace MultiplicationBudget.BRawRing
open OrderedB
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 1800000
variable {K : Type} [CommRing K] [Nontrivial K]

def action (h c j : K) (hc : c*j=1) : Slots K ≃ Slots K :=
  dataEquiv.trans (((Data.translate h).trans (Data.scaling c j hc)).trans dataEquiv.symm)

lemma action_value (h c j : K) (hc : c*j=1) (w : Slots K) :
    raw (action h c j hc w) = c • taylor h (raw w) := by
  change raw (write (Data.rescale c (Data.translate h (parse w)))) = _
  rw [write_value,Data.scaled_value,Data.translated_value,value_raw]

lemma action_g (h c j : K) (hc : c*j=1) (w : Slots K) :
    action h c j hc w 0 = w 0 + 4*h :=
  (Data.moved h (parse w)).chain.prev.prev.prev.base

lemma action_lead (h c j : K) (hc : c*j=1) (w : Slots K) :
    action h c j hc w 32 = c * w 32 := by
  rw [← (raw_top (action h c j hc w)).1,action_value,smul_eq_C_mul,coeff_C_mul]
  have ht : (taylor h (raw w)).coeff 32 = (raw w).coeff 32 := by
    rcases (raw_height w).eq_or_lt with he|lt
    · rw [←he,coeff_taylor_natDegree,coeff_natDegree]
    rw [coeff_eq_zero_of_natDegree_lt ((natDegree_taylor (raw w) h).trans_lt lt),
      coeff_eq_zero_of_natDegree_lt lt]
  rw [ht,(raw_top _).1]

abbrev Solutions (p : K[X]) := {w : Slots K // raw w = p}

omit [Nontrivial K] in
lemma shift_inj (h : K) : Function.Injective (taylor h) := by
  intro p q he
  have e := congrArg (taylor (-h)) he
  rwa [taylor_taylor,taylor_taylor,neg_add_cancel,taylor_zero,taylor_zero] at e

omit [Nontrivial K] in
lemma smul_unit_inj (c j:K) (hc:c*j=1) : Function.Injective (fun p:K[X]=>c • p) := by
  have h : j*c=1 := by rw [mul_comm,hc]
  intro p q he
  have H := congrArg (fun z:K[X]=>j • z) he
  change j • (c • p)=j • (c • q) at H
  simpa only [smul_smul,h,one_smul] using H

def matchFiber (p : K[X]) (h c j : K) (hc : c*j=1) :
    Solutions p ≃ Solutions (c • taylor h p) := by
  refine Equiv.subtypeEquiv (action h c j hc) (fun w => ?_)
  rw [action_value]
  exact ((smul_unit_inj c j hc).comp (shift_inj h)).eq_iff.symm

#print axioms matchFiber
end
end MultiplicationBudget.BRawRing
