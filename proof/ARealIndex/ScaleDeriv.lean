module

public import ARealIndex.AxialChart
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace MultiplicationBudget.ARealIndex
noncomputable section

-- Ordinary partial derivatives in the signed projective coordinates.
def dx (f : ℝ → ℝ → ℝ) (x z : ℝ) : ℝ := deriv (fun u => f u z) x
def dz (f : ℝ → ℝ → ℝ) (x z : ℝ) : ℝ := deriv (f x) z

def radial (f : ℝ → ℝ → ℝ) (x z : ℝ) : ℝ := 4*f x z-z*dz f x z
def radialScaled (F : ℝ → ℝ → ℝ) (t y : ℝ) : ℝ :=
  3*F t y-t*dx F t y/3+y*dz F t y/3

theorem scale_derivatives (f F : ℝ → ℝ → ℝ)
    (hf : Differentiable ℝ (fun p : ℝ × ℝ => f p.1 p.2))
    (hF : Differentiable ℝ (fun p : ℝ × ℝ => F p.1 p.2))
    (h : ∀ t y, f (t*y) (t^3) = t^3*F t y) (t y : ℝ) (ht : t ≠ 0) :
    radial f (t*y) (t^3) = t^3*radialScaled F t y ∧
    dx f (t*y) (t^3) = t^2*dz F t y := by
  let L := fderiv ℝ (fun p : ℝ × ℝ => f p.1 p.2) (t*y,t^3)
  have hL : HasFDerivAt (fun p : ℝ × ℝ => f p.1 p.2) L (t*y,t^3) :=
    (hf (t*y,t^3)).hasFDerivAt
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
    exact (hF (t,y)).comp t hpair
  have hd_y : DifferentiableAt ℝ (F t) y := by
    have hpair : DifferentiableAt ℝ (fun s : ℝ => (t,s)) y := by fun_prop
    exact (hF (t,y)).comp y hpair
  have hprod := ((hasDerivAt_id t).pow 3).mul hd_t.hasDerivAt
  have hyprod := hd_y.hasDerivAt.const_mul (t^3)
  have eqt : L (y,3*t^2) = 3*t^2*F t y+t^3*dx F t y := by
    rw [←hchain_t.deriv, show (fun s => f (s*y) (s^3)) = (fun s => s^3*F s y) from funext fun s => h s y]
    rw [show (fun s : ℝ => s^3*F s y) = (id ^ 3 * fun s => F s y) by rfl]
    simpa [dx] using hprod.deriv
  have eqy : L (t,0) = t^3*dz F t y := by
    rw [←hchain_y.deriv, show (fun s => f (t*s) (t^3)) = (fun s => t^3*F t s) from funext (h t)]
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
  · rw [radial, radialScaled, h, hz]
    rw [eqx] at eqt
    linear_combination (-t/3) * eqt
  · exact hx.trans eqx

end
end MultiplicationBudget.ARealIndex
