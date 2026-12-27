module

public import StructureCompetition.Physical45.High
public import StructureCompetition.PencilSelection.Prefix

/-! NIL-PHYSICAL-44. Exactly four early readouts remain after matching the active rows of two centered monic outputs. -/
@[expose] public section
namespace StructureCompetition.Physical45
open Polynomial IsolatedGaps
open scoped Polynomial
noncomputable section

variable {a b c τ : ℝ} {p q t : ℝ[X]} {j : ℕ}

open PencilSelection

def low : Finset (Fin 45) := {0,1,2,4}

lemma low_iff (i : Fin 45) :
    i ∈ low ↔ i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 4 := by
  simp only [low,Finset.mem_insert,Finset.mem_singleton]
  omega

theorem quartic_early (a b c : ℝ) : quartic a b c ∈ early := by
  have hc : C c ∈ early := by simpa using mul_C_mem c early_one
  exact early.add_mem (early.add_mem (early.add_mem early_X4 (mul_C_mem _ early_X2))
    (mul_C_mem _ early_X)) hc

lemma low_early (a b c τ : ℝ) (i : Fin 45) (hi : i ∈ low) :
    scaled (quartic a b c) τ i ∈ early := by
  rw [scaled_eq]
  apply early.smul_mem
  rcases (low_iff i).mp hi with h|h|h|h
  · simpa [h,row] using early_one
  · simpa [h,row] using early_X
  · simpa [h,row] using early_X2
  simpa [h,row] using quartic_early a b c

def weightAt (a b c τ : ℝ) (p : ℝ[X]) (i : Fin 45) :=
  entry a b c i p / τ^(i.val%4)

lemma active_kernel (hτ : τ ≠ 0) (hp : p.natDegree ≤ 42) (ha : active a b c τ p = 0) :
    p = ∑ i ∈ low, (weightAt a b c τ p i) • scaled (quartic a b c) τ i := by
  refine (scaled_expansion a b c hτ (hp.trans_lt (by decide))).symm.trans
    (Finset.sum_subset (Finset.subset_univ low) ?_).symm
  intro i _ hi
  by_cases h : 42 < i.val
  · rw [entry_high a b c (hp.trans_lt h),zero_div,zero_smul]
  rw [low_iff] at hi
  obtain ⟨j,hj⟩ := (slot_iff i.val).mpr (by omega)
  have eq := congrFun ha j
  rw [active,hj,Pi.zero_apply] at eq
  rw [eq,zero_smul]

theorem active_free (hτ : τ ≠ 0) (hp : (p-q).natDegree ≤ 42)
    (ha : active a b c τ p = active a b c τ q) : p-q ∈ early := by
  rw [active_kernel hτ hp (show active a b c τ (p-q) = 0 by rw [active_sub,ha,sub_self])]
  exact early.sum_mem (fun i hi => early.smul_mem _ (low_early a b c τ i hi))

end
end StructureCompetition.Physical45
