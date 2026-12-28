import SevenPhysicalDerivative
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! A non-injective derivative at a nearby root forces the mixed wall.
No normal form away from the seven given charts is required. -/
namespace StructureCompetition.Physical45.CompensationRoots.Chosen
open Marks45 Set Filter Topology Transition45 MF25.Crossing44
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1200000

def place0 (e : Active) : Params :=
  ((0,(0,(active_split e).1)), (active_split e).2)

theorem place0_diff : Differentiable ℝ place0 := by
  unfold place0
  fun_prop

theorem place0_nil (w : Cubic) : place0 (nil w) = rootParams w := by
  have h := nil_split w (init4 w)
  rw [layer_initial] at h
  unfold place0
  rw [h]
  rfl

theorem at_zero (y : Center) (e : Active) (x : Marks45.Chart) :
    Sys y (place0 e,x) = 0 ↔ model 0 x = e := by
  change model (physicalTable y.a y.b y.c 0) x -
      active_split.symm ((active_split e).1,(active_split e).2) = 0 ↔ _
  rw [table_zero,Prod.eta,active_split.symm_apply_apply,sub_eq_zero]

theorem local_right_inverse {f : Active → Marks45.Chart} {e : Active}
    (df : DifferentiableAt ℝ f e) (hit : ∀ᶠ a in 𝓝 e, model 0 (f a) = a) :
    Function.Injective (fderiv ℝ (model 0) (f e)) := by
  have hm := (model_smooth.differentiable (by simp) (0,f e)).hasFDerivAt
  have ht := hm.comp (f e) ((hasFDerivAt_const (𝕜:=ℝ) (0:TableEntries) (f e)).prodMk
    (hasFDerivAt_id (𝕜:=ℝ) _))
  have hs : DifferentiableAt ℝ (model 0) (f e) := ht.differentiableAt
  have d := hs.hasFDerivAt.comp e df.hasFDerivAt
  have m := d.unique ((hasFDerivAt_id (𝕜:=ℝ) e).congr_of_eventuallyEq hit)
  have dim : Module.finrank ℝ Marks45.Chart = Module.finrank ℝ Active := by
    simp [Active]
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f:=(fderiv ℝ (model 0) (f e)).toLinearMap) dim).mpr
  intro a
  exact ⟨fderiv ℝ f e a, DFunLike.congr_fun m a⟩

theorem sheet_wall {y : Center} {p : Params} {x : Marks45.Chart} {w : Params → ℝ}
    {b : Bool → Params → Marks45.Chart} (s : Sheets (Sys y) p x w b) :
    ∀ᶠ z in 𝓝 (p,x), Sys y z = 0 → (∃ e, place0 e = z.1) →
      ¬Function.Injective (fderiv ℝ (model 0) z.2) → w z.1 = 0 := by
  have hn : Tendsto Prod.fst (𝓝 (p,x)) (𝓝 p) := continuousAt_fst
  filter_upwards [s.covers, hn.eventually s.split, hn.eventually s.exists_near.eventually_nhds,
    hn.eventually s.analytic.eventually_analyticAt] with z covers split roots analytic
  rintro hz ⟨e,he⟩ noninj
  obtain ⟨pos,i,eq⟩ := covers hz
  apply Eq.symm
  apply pos.eq_or_lt.resolve_right
  intro hp
  have db : DifferentiableAt ℝ (b i) (place0 e) := by
    rw [he]
    exact ((split hp).2 i).differentiableAt
  have hit : ∀ᶠ a in 𝓝 e, model 0 (b i (place0 a)) = a := by
    have t : Tendsto place0 (𝓝 e) (𝓝 z.1) := he ▸ place0_diff.continuous.continuousAt
    filter_upwards [t.eventually roots,
      t.eventually (analytic.continuousAt.eventually (lt_mem_nhds hp))] with a h ha
    exact (at_zero y _ _).mp (h ha.le i)
  exact noninj (by
    have j := local_right_inverse (f:=b i ∘ place0) (db.comp e (place0_diff e)) hit
    rw [Function.comp_apply,he,eq] at j
    exact j)

#print axioms sheet_wall
end
end StructureCompetition.Physical45.CompensationRoots.Chosen
