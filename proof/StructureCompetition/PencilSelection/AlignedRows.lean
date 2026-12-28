module

public import StructureCompetition.PencilSelection.PairTranslation
public import Mathlib.Algebra.Polynomial.Reverse

/-!
# Track the subleading row in every multiple-of-four block

PAIR-OBSTRUCTION.md §1. At the kth block the missing centered
row is encoded by coefficient 4k-1 being kτ times coefficient 4k.
This linear condition survives arbitrary readout substitutions.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

def alignedRows (k : ℕ) (τ : ℝ) : Reg :=
  belowRow (4*k) ⊓ LinearMap.ker (lcoeff ℝ (4*k-1) - ((k:ℝ)*τ) • lcoeff ℝ (4*k))

variable {V : Reg} {p q : ℝ[X]} {i j k d n : ℕ} {τ : ℝ}

theorem aligned_iff : p ∈ alignedRows k τ ↔
    p.natDegree ≤ 4*k ∧ p.coeff (4*k-1) = (k:ℝ)*τ*p.coeff (4*k) := by
  rw [alignedRows,Submodule.mem_inf,below_iff,LinearMap.mem_ker,LinearMap.sub_apply,
    LinearMap.smul_apply,lcoeff_apply,lcoeff_apply,smul_eq_mul,sub_eq_zero]

theorem low_aligned (h : p.natDegree < 4*k-1) : p ∈ alignedRows k τ := by
  refine aligned_iff.mpr ⟨by omega,?_⟩
  rw [coeff_eq_zero_of_natDegree_lt h,
    coeff_eq_zero_of_natDegree_lt (show p.natDegree < 4*k by omega),mul_zero]

theorem aligned_lower (h : bounded V d) (hd : d < 4*k-1) : V ≤ alignedRows k τ :=
  fun _ hp => low_aligned ((h _ hp).trans_lt hd)

theorem aligned_bound (k : ℕ) (τ : ℝ) : bounded (alignedRows k τ) (4*k) :=
  fun _ hp => (aligned_iff.mp hp).1

theorem aligned_mono (h : i < j) : alignedRows i τ ≤ alignedRows j τ :=
  aligned_lower (aligned_bound _ _) (by omega)

theorem reverse_product (hp : p.natDegree ≤ i) (hq : q.natDegree ≤ j) (hn : n ≤ i+j) :
    (p*q).coeff (i+j-n) = ∑ k ∈ Finset.range (n+1),
      (p.reflect i).coeff k * (q.reflect j).coeff (n-k) := by
  rw [← revAt_le hn,← coeff_reflect,reflect_mul _ _ hp hq,coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

theorem second_row (hp : p.natDegree ≤ i) (hq : q.natDegree ≤ j)
    (hi : 0 < i) (hj : 0 < j) :
    (p*q).coeff (i+j-1) = p.coeff i*q.coeff (j-1)+p.coeff (i-1)*q.coeff j := by
  rw [reverse_product hp hq (by omega : 1 ≤ i+j)]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,tsub_self,tsub_zero,
    coeff_reflect,revAt_le hi,revAt_le hj,revAt_le (Nat.zero_le _)]

theorem aligned_mul (hi : 0 < i) (hj : 0 < j) (hp : p ∈ alignedRows i τ)
    (hq : q ∈ alignedRows j τ) : p*q ∈ alignedRows (i+j) τ := by
  obtain ⟨hd,he⟩ := aligned_iff.mp hp
  obtain ⟨hd',he'⟩ := aligned_iff.mp hq
  rw [aligned_iff,mul_add]
  refine ⟨natDegree_mul_le.trans (Nat.add_le_add hd hd'),?_⟩
  rw [second_row hd hd' (by omega) (by omega),coeff_mul_add_eq_of_natDegree_le hd hd',he,he']
  push_cast
  ring

theorem aligned_square (hi : 0 < i) (h : V ≤ alignedRows i τ) :
    V*V ≤ alignedRows (i+i) τ := Submodule.mul_le.mpr fun _ hp _ hq => aligned_mul hi hi (h hp) (h hq)

end
end StructureCompetition.PencilSelection
