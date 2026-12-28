import FivePhysical
import ChamberInt
namespace Chapter10.WeakJacobian.Paper.Pert
open Perturbed.Interval Perturbed.Five Perturbed.Chamber Perturbed.Bridge StructureCompetition.SevenMarks
noncomputable section
def projectedNormal (u:Fin 7 → Raw45 → ℝ) (t:Fin 35) (q:Fin 3) : ℝ :=
  let r i j := fderiv ℝ (movingNormal (u (label t i))) baseR (commonV (cols q j))
  det3 (r 0) (r 1) (r 2)
def rowFactor (f:Fin 7→ℝ) (t:Fin 35) : ℝ :=
  den (f (label t 0))*den (f (label t 1))*den (f (label t 2))*(factor t:ℝ)
theorem rowFactor_ne (f:Fin 7→ℝ) (hr:∀ i,Example.R true (f i)=0) (t:Fin 35) :
    rowFactor f t ≠ 0 := by
  unfold rowFactor
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (den_ne (hr _)) (den_ne (hr _))) (den_ne (hr _)))
    (by exact_mod_cast factor_ne t)
theorem proj_connect (f:Fin 7→ℝ) (u:Fin 7→Raw45→ℝ) (hr:∀ i,Example.R true (f i)=0)
    (ha : ∀ i, AnalyticAt ℝ (u i) baseR) (h0 : ∀ i, u i baseR=f i) (t:Fin 35) (q:Fin 3) :
    normal f t q = rowFactor f t * projectedNormal u t q := by
  have h (i j : Fin 3) : weakReal (f (label t i)) (cols q j) =
    den (f (label t i))*fderiv ℝ (movingNormal (u (label t i))) baseR (commonV (cols q j)) := by
    rw [movingNormal_deriv _ (hr _) _ (ha _) (h0 _),physical_row _ (hr _)]
    field_simp [den_ne (hr _)]
  unfold normal row projectedNormal rowFactor det3
  simp_rw [h]
  ring
end
end Chapter10.WeakJacobian.Paper.Pert
