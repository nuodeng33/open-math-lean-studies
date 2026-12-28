module

public import StructureCompetition.SignedGluing.FiveRecovery

/-!
# The monic square root at infinity of an octic

SIGNED-GLUING.md (1). Work in the actual formal power series ring
with the reversed polynomial. Row five corresponds to degree minus one.
-/

@[expose] public section
namespace StructureCompetition.SignedGluing
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

def rootRow (g : ℝ[X]) : ℕ → ℝ
  | 0 => 1
  | n+1 => (g.coeff (revAt 8 (n+1)) -
      ∑ i : Fin n, rootRow g (i.val+1)*rootRow g (n-i.val))/2
termination_by k => k
decreasing_by all_goals omega

def rootSeries (g : ℝ[X]) : HeadSeries := PowerSeries.mk (rootRow g)

theorem rootRow_zero (g : ℝ[X]) : rootRow g 0 = 1 := by rw [rootRow]

theorem root_step (g : ℝ[X]) (n : ℕ) :
    rootRow g (n+1) =
      (g.coeff (revAt 8 (n+1)) -
        ∑ i ∈ Finset.range n, rootRow g (i+1)*rootRow g (n-i))/2 := by
  rw [rootRow,Finset.sum_fin_eq_sum_range]
  congr 2
  exact Finset.sum_congr rfl fun i hi => dite_eq_left (Finset.mem_range.mp hi)

theorem root_square {g : ℝ[X]} (hg : g.coeff 8 = 1) :
    rootSeries g ^ 2 = headSeries 8 g := by
  apply PowerSeries.ext
  intro n
  rw [pow_two,series_product,head_coeff]
  simp only [rootSeries,PowerSeries.coeff_mk]
  cases n with
  | zero => simp [rootRow_zero,hg]
  | succ n =>
    rw [Finset.sum_range_succ,Finset.sum_range_succ',tsub_self,Nat.sub_zero,rootRow_zero]
    simp only [Nat.add_sub_add_right,mul_one,one_mul]
    rw [root_step]
    ring

theorem root_unique {g : ℝ[X]} (hg : g.coeff 8 = 1) {s : HeadSeries}
    (hs : s^2 = headSeries 8 g) (h₀ : PowerSeries.coeff 0 s = 1) : s = rootSeries g := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hs.trans (root_square hg).symm) with h|h
  · exact h
  rw [h,map_neg,rootSeries,PowerSeries.coeff_mk,rootRow_zero] at h₀
  norm_num at h₀

end
end StructureCompetition.SignedGluing
