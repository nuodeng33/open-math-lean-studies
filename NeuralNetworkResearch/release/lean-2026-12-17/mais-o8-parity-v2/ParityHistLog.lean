import ParityHistCone
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue

/-! The fixed-r graph determinant is genuinely smooth in the incoming
slope as well as the point. No fixed-base simplification of a later step. -/
noncomputable section
namespace MAIS.CoinLine.Parity.History
open Set Metric Finset
variable {ι : Type} {D : Dynamics ι} {n : ℕ} {r s : ℝ} {y : Plane}
  {w : Fin n → ι} {z : ListOf n}

open Real
abbrev GraphDomain := Row × Slope

def charge (P : Row → Tangent) (v : GraphDomain) := log (base (P v.1) v.2).det

theorem charge_cd {P : Row → Tangent} {v : GraphDomain}
    (hp : ContDiffAt ℝ 1 P v.1) (h : (base (P v.1) v.2).det ≠ 0) :
    ContDiffAt ℝ 1 (charge P) v := by
  classical
  refine ContDiffAt.log (f:=fun u : GraphDomain => (base (P u.1) u.2).det) ?_ h
  let e := Module.finBasis ℝ Base
  change ContDiffAt ℝ 1 (fun u : GraphDomain =>
    LinearMap.det (base (P u.1) u.2).toLinearMap) v
  simp only [←LinearMap.det_toMatrix e,Matrix.det_apply',LinearMap.toMatrix_apply]
  refine ContDiffAt.sum fun σ _ => ContDiffAt.mul contDiffAt_const ?_
  refine contDiffAt_prod fun i _ => ?_
  let t := LinearMap.toContinuousLinearMap (e.coord (σ i))
  have hf : ContDiffAt ℝ 1 (fun u : GraphDomain => P u.1) v :=
    hp.comp v contDiffAt_fst
  have hh : ContDiffAt ℝ 1 (fun u : GraphDomain => graph u.2 (e i)) v :=
    (contDiffAt_snd.clm_apply contDiffAt_const).prodMk contDiffAt_const
  exact t.contDiff.contDiffAt.comp v (hf.clm_apply hh).snd

theorem cd_lip {f : GraphDomain → ℝ} {E : Set GraphDomain}
    (hc : IsCompact E) (hv : Convex ℝ E) (hd : ∀ u ∈ E, ContDiffAt ℝ 1 f u) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ u ∈ E, ∀ v ∈ E, |f u - f v| ≤ K * dist u v := by
  have hm : ContinuousOn (fderiv ℝ f) E := fun u hu =>
    ((hd u hu).fderiv_right (m:=0) (by simp)).continuousAt.continuousWithinAt
  obtain ⟨K,hk⟩ := hc.exists_bound_of_continuousOn (f:=fderiv ℝ f) hm
  refine ⟨max K 0,le_max_right _ _,?_⟩
  intro u hu v hv'
  rw [←Real.norm_eq_abs, dist_eq_norm]
  exact hv.norm_image_sub_le_of_norm_fderiv_le
    (fun t ht => (hd t ht).differentiableAt le_rfl)
    (fun t ht => (hk t ht).trans (le_max_left _ _)) hv' hu

end MAIS.CoinLine.Parity.History

