module

public import Variations.Main

@[expose] public section
namespace MultiplicationBudget.ShiftProfiles
open Polynomial CutRanks Variations
noncomputable section

open Module Submodule

variable {K : Type} [Field K] {U V W : Space K} {n r j : ℕ}

def shift (V : Space K) (r : ℕ) := V*low K r

def width (V : Space K) (r : ℕ) := finrank K ↥(shift V r)

lemma shifted (hv : FiniteDimensional K V) (r : ℕ) :
    FiniteDimensional K (shift V r) :=
  ((show Bound V (finrank K V) from ⟨hv,le_rfl⟩).mul (low_bound K r)).finite

lemma shift_zero (V : Space K) : shift V 0 = V := by
  have one : low K 0 = 1 := by
    refine le_antisymm ?_ (Submodule.one_le.mpr (mem_low.mpr (by simp)))
    intro p hp
    have eq := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero (mem_low.mp hp))
    rw [Submodule.one_eq_span]
    exact Submodule.mem_span_singleton.mpr ⟨p.coeff 0,by rw [smul_eq_C_mul,mul_one];exact eq.symm⟩
  rw [shift,one,Submodule.mul_one]

lemma shift_mono (V : Space K) (h : j ≤ r) : shift V j ≤ shift V r :=
  mul_le_left (low_mono h)

lemma shifts (V : Space K) (r : ℕ) : V ≤ shift V r :=
  (shift_zero V).ge.trans (shift_mono V (Nat.zero_le _))

lemma shift_map : (shift V r).map (LinearMap.mulLeft K X) ≤ shift V (r+1) := by
  apply Submodule.map_le_iff_le_comap.mpr
  apply Submodule.mul_le.mpr
  intro p hp q hq
  rw [Submodule.mem_comap,LinearMap.mulLeft_apply,mul_left_comm]
  exact Submodule.mul_mem_mul hp (mem_low.mpr (natDegree_mul_le.trans (by
    rw [natDegree_X,add_comm]
    exact Nat.add_le_add_right (mem_low.mp hq) 1)))

lemma shift_step (V : Space K) (r : ℕ) :
    shift V (r+1) = shift V r ⊔ (shift V r).map (LinearMap.mulLeft K X) := by
  refine le_antisymm ?_ (sup_le (shift_mono _ (Nat.le_succ _)) shift_map)
  apply Submodule.mul_le.mpr
  intro p hp q hq
  have smaller : q.divX ∈ low K r := by
    apply mem_low.mpr
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    rw [coeff_divX]
    exact coeff_eq_zero_of_natDegree_lt (Nat.lt_of_le_of_lt (mem_low.mp hq) (by omega))
  have first : p*C (q.coeff 0) ∈ shift V r :=
    Submodule.mul_mem_mul hp (mem_low.mpr (by simp))
  refine Submodule.mem_sup.mpr ⟨_,first,_,⟨_,Submodule.mul_mem_mul hp smaller,rfl⟩,?_⟩
  rw [LinearMap.mulLeft_apply,mul_left_comm X p,←mul_add,add_comm _ (X*_),
    X_mul_divX_add]

end
end MultiplicationBudget.ShiftProfiles
