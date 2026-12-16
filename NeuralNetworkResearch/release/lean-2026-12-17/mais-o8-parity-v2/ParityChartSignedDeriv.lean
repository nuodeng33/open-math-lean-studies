import ParityChartRotate
import Mathlib.Analysis.Calculus.Deriv.MeanValue
/-! # A coercive signed derivative proves injectivity on a convex tube. -/
noncomputable section
namespace MAIS.CoinLine.ParityChart
open MeasureTheory Set Real Filter
open scoped Topology ENNReal RealInnerProductSpace

theorem injective_of_signed_derivative {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {T : H → H} {D : H → H →L[ℝ] H} {U : Set H}
    (hU : Convex ℝ U) (hD : ∀ x, HasFDerivAt T (D x) x) (J : H →L[ℝ] H)
    (hc : ∀ x ∈ U, ∀ z : H, z ≠ 0 → 0 < ⟪z,J (D x z)⟫) :
    Set.InjOn T U := by
  intro x hx y hy ht
  by_contra hxy
  let z := y-x
  have hz : z ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
  let m (t : ℝ) := x+t • z
  let g (t : ℝ) := (innerSL ℝ z) (J (T (m t)))
  have hm (t : ℝ) : HasDerivAt m z t := by
    simpa only [one_smul] using ((hasDerivAt_id t).smul_const z).const_add x
  let L := (innerSL ℝ z).comp J
  have hg (t : ℝ) : HasDerivAt g (L (D (m t) z)) t :=
    L.hasFDerivAt.comp_hasDerivAt t ((hD (m t)).comp_hasDerivAt t (hm t))
  have hmono : StrictMonoOn g (Icc (0:ℝ) 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc ..)
      (fun t _ => (hg t).continuousAt.continuousWithinAt) ?_
    intro t ht'
    rw [interior_Icc] at ht'
    have ht'' : m t ∈ U := by
      convert hU.lineMap_mem hx hy (Ioo_subset_Icc_self ht') using 1
      change x+t • z = _
      rw [AffineMap.lineMap_apply_module]
      change x+t • (y-x) = _
      simp only [sub_smul,add_smul,one_smul,neg_smul,smul_sub]
      abel
    rw [(hg t).deriv]
    exact hc _ ht'' z hz
  have h11 : g 0 < g 1 := hmono (by norm_num) (by norm_num) (by norm_num)
  have h1 : x+(1:ℝ) • z = y := by change x+(1:ℝ) • (y-x) = y; rw [one_smul]; abel
  have h0 : x+(0:ℝ) • z = x := by rw [zero_smul,add_zero]
  have he : g 0 = g 1 := by
    change L (T (x+(0:ℝ) • z)) = L (T (x+(1:ℝ) • z))
    rw [h0,h1,ht]
  exact (ne_of_lt h11) he

#print axioms injective_of_signed_derivative


end MAIS.CoinLine.ParityChart
