module

public import ARealIndex.SphereScaleDeriv

@[expose] public section
namespace MultiplicationBudget.ARealIndex
open Filter Topology
noncomputable section

theorem radial_slope_at (f H : ℝ → ℝ → ℝ) (t y : ℝ) (ht : t≠0)
    (hH : DifferentiableAt ℝ (H t) y)
    (h : (fun v => radial f (t*v) (t^3)) =ᶠ[𝓝 y] (fun v => t^3*H t v)) :
    dx (radial f) (t*y) (t^3)=t^2*dz H t y := by
  have hy : (t*y)/t=y := by field_simp
  have htdiv : HasDerivAt (fun x : ℝ => x/t) (1/t) (t*y) :=
    (hasDerivAt_id (t*y)).div_const t
  have hc : Tendsto (fun x : ℝ => x/t) (𝓝 (t*y)) (𝓝 y) := by
    have hh := htdiv.continuousAt.tendsto
    rwa [hy] at hh
  have heq : (fun x => radial f x (t^3)) =ᶠ[𝓝 (t*y)] (fun x => t^3*H t (x/t)) := by
    filter_upwards [h.comp_tendsto hc] with x hx
    change radial f (t*(x/t)) (t^3)=t^3*H t (x/t) at hx
    rwa [show t*(x/t)=x by field_simp] at hx
  unfold dx
  rw [heq.deriv_eq]
  have HD' : HasDerivAt (fun x => H t (x/t)) (dz H t y*(1/t)) (t*y) := by
    have hh := (hy.symm ▸ hH.hasDerivAt).comp (t*y) htdiv
    simpa [Function.comp_def,hy,dz] using hh
  rw [(HD'.const_mul (t^3)).deriv]
  field_simp

end
end MultiplicationBudget.ARealIndex
