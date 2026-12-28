import Mathlib.Topology.OpenPartialHomeomorph.Composition
import RadialDerivative
import CoordinateReplace
namespace Chapter10.WeakJacobian.Paper.Pert
open Filter Topology Set
noncomputable section
theorem radius_analytic (x:Slice3):AnalyticAt ℝ radiusSq x :=
  Finset.analyticAt_fun_sum _ fun i _=>((ContinuousLinearMap.proj (R:=ℝ) i : Slice3→L[ℝ]ℝ).analyticAt x).fun_pow 2
theorem crossing_local (C:OpenPartialHomeomorph Slice3 Slice3) (cs:(0:Slice3)∈C.source)
    (cz:C 0=0) (ca:AnalyticAt ℝ C 0) (ia:AnalyticAt ℝ C.symm 0) (k:Fin 3) :
    ∀ᶠ x in 𝓝 (0:Slice3),x≠0→(∀ i:Fin 3,i≠k→C x i=0)→
    ∃ Q:OpenPartialHomeomorph Slice3 Slice3,x∈Q.source ∧ AnalyticAt ℝ Q x ∧
       AnalyticAt ℝ Q.symm (Q x) ∧ ∀ᶠ w in 𝓝 x, ∀ i:Fin 3,
       Q w i=if i=k then radiusSq w else C w i := by
  let R:=radiusSq ∘ C.symm
  have tc:Tendsto C (𝓝 (0:Slice3)) (𝓝 0):=by simpa only [cz] using ca.continuousAt.tendsto
  have tsk:Tendsto (fun x:Slice3=>C x k) (𝓝 0) (𝓝 (0:ℝ)):=
    (continuous_apply k).continuousAt.tendsto.comp tc
  filter_upwards [C.open_source.mem_nhds cs,ca.eventually_analyticAt,tc.eventually ia.eventually_analyticAt,
    tsk.eventually (chart_axis_tangent C cs cz ca ia k)] with x hx cax cix rad
  intro nx hxax
  let t:=C x k
  have cx:C x=axisMap k t:=by
    funext i;rw [axis_at];split_ifs with he
    · rw [he]
    · exact hxax i he
  have nt:t≠0:=by
    intro tz;apply nx;apply C.injOn hx cs;rw [cz,cx,tz];exact zero_smul _ _
  have aR:AnalyticAt ℝ R (C x):=(radius_analytic _).comp cix
  have ax:HasDerivAt (axisMap k) (basisVec k) t :=by
    simpa only [axisMap,one_smul] using! ((hasDerivAt_id' t).smul_const (basisVec k))
  have dr:=aR.differentiableAt.hasFDerivAt
  rw [cx] at dr
  have dc:deriv (R ∘ axisMap k) t=fderiv ℝ R (C x) (basisVec k) := by
    rw [cx];exact (dr.comp_hasDerivAt _ ax).deriv
  have nz:fderiv ℝ R (C x) (basisVec k)≠0:= (dc.symm ▸ (rad nt):_)
  obtain ⟨D,hD,ds,da,di⟩:=radialReplace_chart R k (C x) aR nz
  let Q:=C.trans D
  have qx: x∈Q.source:=⟨hx,ds⟩
  have xx:C.symm (C x)=x:=C.left_inv hx
  have ix:D.symm (D (C x))=C x:=D.left_inv ds
  have im:AnalyticAt ℝ Q.symm (Q x):=by
    change AnalyticAt ℝ (C.symm ∘ D.symm) (D (C x));apply AnalyticAt.comp _ di
    rw [ix];exact cix
  refine ⟨Q,qx,da.comp cax,im,?_⟩
  filter_upwards [C.open_source.mem_nhds hx] with w hw
  intro i
  change D (C w) i=_
  rw [hD]
  change (if i=k then radiusSq (C.symm (C w)) else C w i)=_
  rw [C.left_inv hw]
#print axioms crossing_local
end
end Chapter10.WeakJacobian.Paper.Pert
