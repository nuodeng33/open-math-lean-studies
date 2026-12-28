module

public import StructureCompetition.PencilSelection.SquareStrip

/-!
# Ten coefficients of the two leading columns

PAIR-OBSTRUCTION.md (7a). Expand the relevant coefficients
in descending order by multiplying the two reversed polynomials.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

variable {H T : ℝ[X]}

theorem reversed_index (d n : ℕ) : revAt d n = if n ≤ d then d-n else n := rfl

theorem ReducedBasis.seventh (h : ReducedBasis H T) : H.coeff 7 = 0 := by
  simpa only [mul_zero,zero_mul] using (aligned_iff.mp h.h8).2

theorem ReducedBasis.eleventh (h : ReducedBasis H T) : T.coeff 11 = 0 := by
  simpa only [mul_zero,zero_mul] using (aligned_iff.mp h.t12).2

theorem ReducedBasis.tt_22 (h : ReducedBasis H T) :
    (T*T).coeff 22 = 2*T.coeff 10 := by
  rw [show 22 = 12+12-2 from rfl,
    reverse_product h.tdeg h.tdeg (by decide : 2 ≤ 12+12)]
  norm_num [Finset.sum_range_succ,coeff_reflect,reversed_index,h.top12,h.eleventh]
  ring

theorem ReducedBasis.tt_21 (h : ReducedBasis H T) :
    (T*T).coeff 21 = 2*T.coeff 9 := by
  rw [show 21 = 12+12-3 from rfl,
    reverse_product h.tdeg h.tdeg (by decide : 3 ≤ 12+12)]
  norm_num [Finset.sum_range_succ,coeff_reflect,reversed_index,h.top12,h.eleventh]
  ring

theorem ReducedBasis.tt_20 (h : ReducedBasis H T) :
    (T*T).coeff 20 = (T.coeff 10)^2 := by
  rw [show 20 = 12+12-4 from rfl,
    reverse_product h.tdeg h.tdeg (by decide : 4 ≤ 12+12)]
  norm_num [Finset.sum_range_succ,coeff_reflect,reversed_index,h.top12,h.eleventh,h.floor]
  ring

theorem ReducedBasis.tt_19 (h : ReducedBasis H T) :
    (T*T).coeff 19 = 2*T.coeff 7+2*T.coeff 10*T.coeff 9 := by
  rw [show 19 = 12+12-5 from rfl,
    reverse_product h.tdeg h.tdeg (by decide : 5 ≤ 12+12)]
  norm_num [Finset.sum_range_succ,coeff_reflect,reversed_index,h.top12,h.eleventh,h.floor]
  ring

theorem ReducedBasis.tt_18 (h : ReducedBasis H T) :
    (T*T).coeff 18 = 2*T.coeff 6+(T.coeff 9)^2 := by
  rw [show 18 = 12+12-6 from rfl,
    reverse_product h.tdeg h.tdeg (by decide : 6 ≤ 12+12)]
  norm_num [Finset.sum_range_succ,coeff_reflect,reversed_index,h.top12,h.eleventh,h.floor]
  ring

theorem ReducedBasis.tt_17 (h : ReducedBasis H T) :
    (T*T).coeff 17 = 2*T.coeff 5+2*T.coeff 10*T.coeff 7 := by
  rw [show 17 = 12+12-7 from rfl,
    reverse_product h.tdeg h.tdeg (by decide : 7 ≤ 12+12)]
  norm_num [Finset.sum_range_succ,coeff_reflect,reversed_index,h.top12,h.eleventh,h.floor]
  ring

theorem ReducedBasis.tt_15 (h : ReducedBasis H T) :
    (T*T).coeff 15 = 2*T.coeff 3+2*T.coeff 10*T.coeff 5+2*T.coeff 9*T.coeff 6 := by
  rw [show 15 = 12+12-9 from rfl,
    reverse_product h.tdeg h.tdeg (by decide : 9 ≤ 12+12)]
  norm_num [Finset.sum_range_succ,coeff_reflect,reversed_index,h.top12,h.eleventh,h.floor,h.zero12.1]
  ring

theorem ReducedBasis.th_20 (h : ReducedBasis H T) :
    (T*H).coeff 20 = 1 := by
  rw [show 20 = 12+8-0 from rfl,
    reverse_product h.tdeg h.hdeg (by decide : 0 ≤ 12+8)]
  norm_num [Finset.sum_range_succ,coeff_reflect,reversed_index,h.top12,h.top8]

theorem ReducedBasis.th_19 (h : ReducedBasis H T) :
    (T*H).coeff 19 = 0 := by
  rw [show 19 = 12+8-1 from rfl,
    reverse_product h.tdeg h.hdeg (by decide : 1 ≤ 12+8)]
  norm_num [Finset.sum_range_succ,coeff_reflect,reversed_index,h.top12,h.top8,h.eleventh,h.seventh]

theorem ReducedBasis.th_18 (h : ReducedBasis H T) :
    (T*H).coeff 18 = T.coeff 10+H.coeff 6 := by
  rw [show 18 = 12+8-2 from rfl,
    reverse_product h.tdeg h.hdeg (by decide : 2 ≤ 12+8)]
  norm_num [Finset.sum_range_succ,coeff_reflect,reversed_index,h.top12,h.top8,h.eleventh,h.seventh]
  ring

theorem ReducedBasis.th_17 (h : ReducedBasis H T) :
    (T*H).coeff 17 = T.coeff 9+H.coeff 5 := by
  rw [show 17 = 12+8-3 from rfl,
    reverse_product h.tdeg h.hdeg (by decide : 3 ≤ 12+8)]
  norm_num [Finset.sum_range_succ,coeff_reflect,reversed_index,h.top12,h.top8,h.eleventh,h.seventh]
  ring

theorem ReducedBasis.th_15 (h : ReducedBasis H T) :
    (T*H).coeff 15 = T.coeff 7+H.coeff 3+T.coeff 10*H.coeff 5+T.coeff 9*H.coeff 6 := by
  rw [show 15 = 12+8-5 from rfl,
    reverse_product h.tdeg h.hdeg (by decide : 5 ≤ 12+8)]
  norm_num [Finset.sum_range_succ,coeff_reflect,reversed_index,h.top12,h.top8,h.eleventh,h.seventh,h.floor,h.zero8.1]
  ring

end
end StructureCompetition.PencilSelection
