module

public import ARealIndexLocal.TransposeField
public import ARealIndexLocal.GridLocalBridge
public import ARealIndexLocal.PolarZeroFinset

@[expose] public section
namespace MultiplicationBudget.ARealIndexLocal
open Set Filter Topology
noncomputable section
local instance : Fact (0 < (2*Real.pi : ℝ)) := ⟨by positivity⟩

def polarMap (q : ℝ × ℝ) := polar q.1 q.2

theorem polarMap_deriv (q : ℝ × ℝ) :
    HasFDerivAt polarMap (lin2 (Real.cos q.2) (-q.1*Real.sin q.2) (Real.sin q.2) (q.1*Real.cos q.2)) q := by
  rcases q with ⟨r,θ⟩
  have h : DifferentiableAt ℝ polarMap (r,θ) := by unfold polarMap polar; fun_prop
  have H := matrix_fderiv (fun r θ : ℝ=>r*Real.cos θ) (fun r θ : ℝ=>r*Real.sin θ) r θ h
  have h1 : deriv (fun x : ℝ => x*Real.cos θ) r=Real.cos θ := by
    simp
  have h2 : deriv (fun x : ℝ => r*Real.cos x) θ= -r*Real.sin θ := by
    simpa only [mul_neg,neg_mul] using ((Real.hasDerivAt_cos θ).const_mul r).deriv
  have h3 : deriv (fun x : ℝ => x*Real.sin θ) r=Real.sin θ := by
    simp
  have h4 : deriv (fun x : ℝ => r*Real.sin x) θ=r*Real.cos θ :=
    ((Real.hasDerivAt_sin θ).const_mul r).deriv
  rw [h1,h2,h3,h4] at H
  exact H

theorem polarMap_det (q : ℝ × ℝ) :
    det2 (Real.cos q.2) (-q.1*Real.sin q.2) (Real.sin q.2) (q.1*Real.cos q.2)=q.1 := by
  unfold det2
  linear_combination q.1*Real.sin_sq_add_cos_sq q.2

/-- A positive radius polar map preserves local index of the original Cartesian
    field without rotating its values. Thus the grid is on the (r,θ) rectangle,
    while field components are in one fixed planar frame. -/
theorem polar_field_local_index (W : (ℝ × ℝ) → ℝ × ℝ) (q : ℝ × ℝ) (hq : 0<q.1)
    (a b c d : ℝ) (hD : det2 a b c d≠0)
    (hz : W (polarMap q)=0)
    (hder : HasFDerivAt W (lin2 a b c d) (polarMap q))
    (ρ : ℝ) (hρ : 0<ρ) (hcont : ∀ x, ‖x-polarMap q‖<ρ → ContinuousAt W x) :
    AIndexGeometry.hasLocalIndex (fun x => pairC (W (polarMap x))) q
      (if 0<det2 a b c d then 1 else -1) := by
  let A := Real.cos q.2
  let B := -q.1*Real.sin q.2
  let C := Real.sin q.2
  let D := q.1*Real.cos q.2
  let U := W ∘ polarMap
  have hJ : det2 A B C D=q.1 := polarMap_det q
  have hU := hder.comp q (polarMap_deriv q)
  change HasFDerivAt U ((lin2 a b c d).comp (lin2 A B C D)) q at hU
  rw [lin2_comp] at hU
  have hdet : det2 (a*A+b*C) (a*B+b*D) (c*A+d*C) (c*B+d*D)=det2 a b c d*q.1 := by
    rw [det2_comp,hJ]
  have hne : det2 (a*A+b*C) (a*B+b*D) (c*A+d*C) (c*B+d*D)≠0 := by
    rw [hdet]; exact mul_ne_zero hD hq.ne'
  have hpolar : Continuous polarMap := by unfold polarMap polar; fun_prop
  have hnear : ∀ᶠ x in 𝓝 q, ‖polarMap x-polarMap q‖<ρ := by
    have H : ∀ᶠ x in 𝓝 q, polarMap x ∈ Metric.ball (polarMap q) ρ :=
      (hpolar.continuousAt (x:=q)).eventually (Metric.ball_mem_nhds _ hρ)
    simpa only [Metric.mem_ball,dist_eq_norm] using H
  obtain ⟨ε,hε,Hε⟩ := Metric.eventually_nhds_iff.mp hnear
  have hUc (x : ℝ × ℝ) (hx : ‖x-q‖<ε) : ContinuousAt U x :=
    (hcont _ (Hε (by simpa only [dist_eq_norm] using hx))).comp hpolar.continuousAt
  have hsign : 0<det2 (a*A+b*C) (a*B+b*D) (c*A+d*C) (c*B+d*D) ↔ 0<det2 a b c d := by
    rw [hdet]; exact mul_pos_iff_of_pos_right hq
  have Hind := local_map_winding U q _ _ _ _ hne hz hU ε hε hUc
  have hwind : ∃ δ : ℝ, 0<δ ∧ ∀ R : ℝ, 0<R → R<δ →
      ∃ (hc : Continuous (localMapVector U q R)) (hn : ∀ t, localMapVector U q R t≠0),
        AEndWinding.loopWinding (pairLoop _ hc hn (localMapVector_closed U q R))=
          (if 0<det2 a b c d then 1 else -1) := by
    simpa only [hsign] using Hind
  exact grid_index_of_local_map U q _ hwind ε hε hUc
end
end MultiplicationBudget.ARealIndexLocal
