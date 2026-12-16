import ParityChartDetLimit
import ParitySingleBarrier
import ParityRecurrentPartial
/-! Both actual signed-gradient map extensions at a single neutral limit.
No certificate about just the linearized ordinary differential equation. -/

noncomputable section
namespace MAIS.CoinLine.Parity.Sparse
open MAIS.CoinLine Mixed Chamber Finset Filter SingleTail ParityChart MeasureTheory
open scoped Topology
set_option maxRecDepth 4096
set_option maxHeartbeats 600000
attribute [local instance] netHaar
attribute [local irreducible] live
variable {η : ℝ} {M : Finset Site} {S : State}

theorem upper_value (ha : a S = 0) (j : Fin 3) :
    upper4 η M S j =
      η * (∑ i ∈ M, weight eps i / 2 * label i * g (u (unit4 j.succ)) i) := by
  rw [upper4,entry4_formula ha,if_neg (Fin.succ_ne_zero j).symm,
       zero_add,Finset.sum_ite_mem,Finset.univ_inter,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [unit4_amp,unit4_amp,if_pos rfl,if_neg (Fin.succ_ne_zero j).symm]
  ring

theorem upper_mass (ha : a S = 0) :
    ∑ j, upper4 η M S j ^ 2 = η^2 * size (gradient0 M) := by
  simp only [upper_value ha]
  rw [Fin.sum_univ_three]
  norm_num [u,unit4_zero,g,gate,x,size,gradient0,Fin.ext_iff,Fin.val_succ]
  ring

theorem one_det (ha : a S = 0) (hm : Frozen.Admits M (u S)) :
    (fderiv ℝ (frozen4 η M) (coords 1 S)).det =
      -1 - (2-limitQ η (u S)) - SingleTail.exponent η (u S) M := by
  have hh : ∀ i : Site, (if i ∈ M then g (u S) i ^ 2 else 0) = max (g (u S) i) 0 ^ 2 := by
    intro i
    rw [←hm i]
    split <;> simp
  rw [frozen4_det_at_endpoint ha hh,upper_mass ha,SingleTail.exponent]
  ring

theorem expanding_pair (ha : a S = 0) (hm : Frozen.Admits M (u S))
    (hb : balanced (u S)) (hq : limitQ η (u S) < 2)
    (he : 0 ≤ SingleTail.exponent η (u S) M) :
    1 < |(fderiv ℝ (frozen4 η M ∘ frozen4 η M) (coords 1 S)).det| := by
  have h := frozen4_contDiff η M
  have hh : frozen4 η M (coords 1 S) = coords 1 S := by
    simp only [frozen4,Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply,
      Frozen.admits_fixed ha hm hb]
  have hmul (P H : MAIS.CoinLine.Flat 1 →L[ℝ] MAIS.CoinLine.Flat 1) : (P.comp H).det = P.det * H.det :=
    LinearMap.det_comp P.toLinearMap H.toLinearMap
  rw [fderiv_comp _ (h.differentiable le_rfl _) (h.differentiable le_rfl _),hh,
    hmul,one_det ha hm,abs_mul]
  have hn : 1 < |-1 - (2-limitQ η (u S)) - SingleTail.exponent η (u S) M| :=
    (lt_abs.mpr (Or.inr (by linarith)))
  nlinarith [sq_nonneg (|-1 - (2-limitQ η (u S)) - SingleTail.exponent η (u S) M|-1)]

#print axioms expanding_pair
end MAIS.CoinLine.Parity.Sparse
