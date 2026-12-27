import SixthActualNumeratorSource

namespace MultiplicationBudget.BRowBridge
open Polynomial OrderedB
noncomputable section
variable {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
set_option maxHeartbeats 620000

theorem actual_centered_map [Nontrivial S] {Y : R[X]} {n : ℕ} (hy : Centered Y n) :
    Centered (Y.map φ) n := by
  have h : (Y.map φ).natDegree = n := (hy.monic.natDegree_map φ).trans hy.degree
  refine ⟨hy.monic.map φ,h,?_⟩
  by_cases hn : n=0
  · rw [nextCoeff,h,hn,ite_eq_left rfl]
  · rw [nextCoeff_of_natDegree_pos (by omega),h,coeff_map,hy.prev (by omega),map_zero]

theorem actual_h_map [Nontrivial R] {Y T : R[X]} (hy : Centered Y 32) (ht : Centered T 12) :
    φ (hOf Y T) = hOf (Y.map φ) (T.map φ) := by
  unfold hOf
  rw [←actual_v_map φ ht,←actual_w_map φ hy ht]
  simp [coeff_map,map_ofNat]

#print axioms actual_centered_map
#print axioms actual_h_map
end
end MultiplicationBudget.BRowBridge
