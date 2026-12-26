module

public import NormalB.Labels
public import ReflectionB.GenericParity

/-! Preserve the actual 33-coordinate count on every translated and scaled target. -/
@[expose] public section
namespace MultiplicationBudget.NormalB
open Polynomial OrderedB ReflectionB
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 1800000

variable {K : Type} [Field K] {p : K[X]}

def solutions (p : K[X]) (hp : p.natDegree ≤ 32) : Solutions p ≃ Fiber (vec p) := by
  refine Equiv.subtypeEquiv (Equiv.refl (Slots K)) (fun w => ?_)
  change raw w = p ↔ vec (raw w) = vec p
  refine ⟨congrArg vec,fun e => ?_⟩
  exact (series_vec (raw_height w)).symm.trans ((congrArg series e).trans (series_vec hp))

lemma asRaw_centered [CharZero K] (hp : Centered p 32) : Function.Bijective (asRaw p) := by
  refine ⟨asRaw_inj _,?_⟩
  have ht : p.coeff 32 ≠ 0 := hp.top.trans_ne one_ne_zero
  have e : normalized p = p := by
    have hz : p.coeff 31 = 0 := hp.prev (by decide)
    simp [normalized,offset,scale,hz,hp.top]
  exact e ▸ asRaw_surj ht

def expand (h c : K) (x : Labels K) := c • taylor h (target x)

lemma expand_cap (h c : K) (x : Labels K) : (expand h c x).natDegree ≤ 32 := by
  exact (natDegree_smul_le ..).trans ((natDegree_taylor ..).trans_le (target_top x).degree.le)

def countEquiv [CharZero K] (h c : K) (hc : c ≠ 0) (x : Labels K) :
    rawFiber (target x) ≃ Fiber (vec (expand h c x)) :=
  (Equiv.ofBijective _ (asRaw_centered (target_top x))).trans
    ((matchFiber _ h c hc).trans (solutions _ (expand_cap h c x)))

end
end MultiplicationBudget.NormalB
