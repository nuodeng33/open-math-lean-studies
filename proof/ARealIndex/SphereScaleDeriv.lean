module

public import ARealIndex.ScaleDeriv

@[expose] public section

namespace MultiplicationBudget.ARealIndex
open Filter Topology
noncomputable section

theorem scale_derivatives_at (f F : ℝ → ℝ → ℝ)
    (t y : ℝ) (ht : t ≠ 0)
    (hf : DifferentiableAt ℝ (fun p : ℝ × ℝ => f p.1 p.2) (t*y,t^3))
    (hF : DifferentiableAt ℝ (fun p : ℝ × ℝ => F p.1 p.2) (t,y))
    (h : (fun p : ℝ × ℝ => f (p.1*p.2) (p.1^3)) =ᶠ[𝓝 (t,y)] (fun p => p.1^3*F p.1 p.2)) :
    radial f (t*y) (t^3) = t^3*radialScaled F t y ∧
    dx f (t*y) (t^3) = t^2*dz F t y := by
  let L := fderiv ℝ (fun p : ℝ × ℝ => f p.1 p.2) (t*y,t^3)
  have hL : HasFDerivAt (fun p : ℝ × ℝ => f p.1 p.2) L (t*y,t^3) :=
    hf.hasFDerivAt
  have hx : dx f (t*y) (t^3) = L (1,0) := by
    have H := hL.comp_hasDerivAt (t*y) ((hasDerivAt_id (t*y)).prodMk
      (hasDerivAt_const (t*y) (t^3)))
    simpa [dx, Function.comp_def] using H.deriv
  have hz : dz f (t*y) (t^3) = L (0,1) := by
    have H := hL.comp_hasDerivAt (t^3) ((hasDerivAt_const (t^3) (t*y)).prodMk
      (hasDerivAt_id (t^3)))
    simpa [dz, Function.comp_def] using H.deriv
  have hchain_t : HasDerivAt (fun s => f (s*y) (s^3)) (L (y,3*t^2)) t := by
    have H := hL.comp_hasDerivAt t (((hasDerivAt_id t).mul_const y).prodMk
      ((hasDerivAt_id t).pow 3))
    simpa [Function.comp_def] using H
  have hchain_y : HasDerivAt (fun s => f (t*s) (t^3)) (L (t,0)) y := by
    have H := hL.comp_hasDerivAt y (((hasDerivAt_id y).const_mul t).prodMk
      (hasDerivAt_const y (t^3)))
    simpa [Function.comp_def] using H
  have hd_t : DifferentiableAt ℝ (fun s => F s y) t := by
    have hpair : DifferentiableAt ℝ (fun s : ℝ => (s,y)) t := by fun_prop
    exact hF.comp t hpair
  have hd_y : DifferentiableAt ℝ (F t) y := by
    have hpair : DifferentiableAt ℝ (fun s : ℝ => (t,s)) y := by fun_prop
    exact hF.comp y hpair
  have htEq : (fun s => f (s*y) (s^3)) =ᶠ[𝓝 t] (fun s => s^3*F s y) :=
    h.comp_tendsto (by fun_prop : ContinuousAt (fun s : ℝ => (s,y)) t).tendsto
  have hyEq : (fun s => f (t*s) (t^3)) =ᶠ[𝓝 y] (fun s => t^3*F t s) :=
    h.comp_tendsto (by fun_prop : ContinuousAt (fun s : ℝ => (t,s)) y).tendsto
  have h0 : f (t*y) (t^3)=t^3*F t y := h.eq_of_nhds
  have hprod := ((hasDerivAt_id t).pow 3).mul hd_t.hasDerivAt
  have hyprod := hd_y.hasDerivAt.const_mul (t^3)
  have eqt : L (y,3*t^2) = 3*t^2*F t y+t^3*dx F t y := by
    rw [←hchain_t.deriv,htEq.deriv_eq]
    rw [show (fun s : ℝ => s^3*F s y) = (id ^ 3 * fun s => F s y) by rfl]
    simpa [dx] using hprod.deriv
  have eqy : L (t,0) = t^3*dz F t y := by
    rw [←hchain_y.deriv,hyEq.deriv_eq]
    exact hyprod.deriv
  have lin (a b : ℝ) : L (a,b) = a*L (1,0)+b*L (0,1) := by
    have H : (a,b) = a • ((1,0) : ℝ × ℝ) + b • ((0,1) : ℝ × ℝ) := by simp
    calc
      L (a,b) = L (a • ((1,0) : ℝ × ℝ) + b • ((0,1) : ℝ × ℝ)) := congrArg L H
      _ = _ := by rw [map_add, map_smul, map_smul]; rfl
  rw [lin] at eqt eqy
  simp only [zero_mul, add_zero] at eqy
  have eqx : L (1,0) = t^2*dz F t y := by
    apply mul_left_cancel₀ ht
    linear_combination eqy
  constructor
  · rw [radial, radialScaled, h0, hz]
    rw [eqx] at eqt
    linear_combination (-t/3) * eqt
  · exact hx.trans eqx


end
end MultiplicationBudget.ARealIndex
