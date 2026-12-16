import ParityChartPrimeSectors
import ParityChartPrimeActualAxes

/-! Two different genuine weak masks at a nonzero common point can
differ only at one tied site; their gradient difference is exactly
the signed integer training vector of that site. -/
noncomputable section
namespace MAIS.CoinLine.ParityChart
open MeasureTheory Set Real Filter Finset Metric
open scoped Topology ENNReal RealInnerProductSpace Classical
open MAIS.CoinLine MAIS.CoinLine.Parity MAIS.CoinLine.Parity.Original MAIS.CoinLine.Mixed

def dgDifference (m n : Choice) : IVec :=
  (Length827Bridge.skipped .count n 68-Length827Bridge.skipped .count m 68,
   Length827Bridge.skipped .price n 68-Length827Bridge.skipped .price m 68,
   Length827Bridge.skipped .coin n 68-Length827Bridge.skipped .coin m 68)

theorem dg_difference_eq (m n : Choice) : dgForce m-dgForce n =
    Length827Grid.D • dgDifference m n := by
  have h (f : Length827Grid.Field) : dgCoord m f-dgCoord n f=
      Length827Grid.D*(Length827Bridge.skipped f n 68-Length827Bridge.skipped f m 68) := by
    unfold dgCoord
    ring
  simp only [dgForce,dgDifference,Prod.smul_mk,Prod.mk_sub_mk,zsmul_eq_mul,Int.cast_id,h]

theorem different_mask_e {b : OrthonormalBasis (Fin 3) ℝ E3} {m n : OpenMasks b} (hmn : m≠n) :
    primeDot (intToPrime (dgDifference (openChoice m) (openChoice n))) ePrime ≠ 0 := by
  intro he
  apply hmn
  apply openMask_e_residue_inj
  unfold primeDot intToPrime dgDifference ePrime at he
  push_cast at he
  push_cast [omittedE]
  linear_combination -he

theorem primeDot_comm (u v : PVec) : primeDot u v=primeDot v u := by unfold primeDot; ring

theorem different_mask_eActual {b : OrthonormalBasis (Fin 3) ℝ E3}
    {m n : OpenMasks b} (hmn : m≠n) :
    (intDot eActual (dgDifference (openChoice m) (openChoice n)) : PR) ≠ 0 := by
  rw [←primeDot_cast,reduce_eActual,primeDot_smul_left,primeDot_comm ePrime]
  exact mul_ne_zero prime895_ne_zero (different_mask_e hmn)

#print axioms dg_difference_eq
#print axioms different_mask_e
#print axioms different_mask_eActual


end MAIS.CoinLine.ParityChart
