import ParitySameNearSpectrum

/-! Exact real/complex separation of the residual quadratic of a physical
two-mask characteristic pencil.  A complex pair is not discarded. -/
noncomputable section
namespace MAIS.CoinLine.Parity.SingleTail
open Matrix Polynomial Set
open scoped Matrix

def pencilTrace (q x y : ℝ) := q^2+2*x*y+2
def pencilMinor (q x y z : ℝ) := 2*q^2+q*(x^2+y^2+z^2)+(1+x*y)^2
def pencilDet (q x y z : ℝ) := (q+x^2)*(q+y^2+z^2)

theorem pencil_Coeffs (q x y z t : ℝ) :
    pencil q x y z t = -t^3+pencilTrace q x y*t^2-pencilMinor q x y z*t+pencilDet q x y z := by
  simp [pencil,pencilTrace,pencilMinor,pencilDet,alternatingJac3,det_fin_three]
  ring

theorem pencil_residual_quad {q x y z r : ℝ} (hr : pencil q x y z r = 0) :
    let s := pencilTrace q x y-r
    let d := pencilMinor q x y z-r*s
    (∀ t : ℝ, pencil q x y z t = -(t-r)*(t^2-s*t+d)) ∧
      pencilDet q x y z=r*d := by
  rw [pencil_Coeffs] at hr
  dsimp only
  refine ⟨fun t => ?_,?_⟩
  · rw [pencil_Coeffs]
    linear_combination hr
  · linear_combination hr

theorem residual_root_confinement {q x y z r s d : ℝ}
    (hfac : ∀ t : ℝ, pencil q x y z t = -(t-r)*(t^2-s*t+d))
    (hu : ∀ t > 1, pencil q x y z t = 0 → t=r)
    (hN : ∀ t ≤ 0, 0 < pencil q x y z t)
    (hS : deriv (pencil q x y z) r < 0) :
    0 < r^2-s*r+d ∧ ∀ t, t^2-s*t+d = 0 → t ∈ Ioc 0 1 := by
  have hD : HasDerivAt (pencil q x y z) (-(r^2-s*r+d)) r := by
    have H := (((hasDerivAt_id r).sub_const r).neg.mul
      ((((hasDerivAt_id r).pow 2).sub ((hasDerivAt_id r).const_mul s)).add_const d))
    convert H using 1
    · ext t
      exact hfac t
    · simp
  rw [hD.deriv] at hS
  have hR : 0 < r^2-s*r+d := by linarith
  refine ⟨hR,fun t ht => ⟨?_,?_⟩⟩
  · by_contra! h
    have HH := hN t h
    rw [hfac,ht,mul_zero] at HH
    exact lt_irrefl _ HH
  · by_contra! h
    have HH : t=r := hu t h (by rw [hfac,ht,mul_zero])
    subst t
    exact hR.ne' ht

theorem actual_pencil_algebra {q x y z r : ℝ} (hr0 : pencil q x y z r=0) :
    let A := alternatingJac3 q x y z
    let s := pencilTrace q x y-r
    let d := pencilMinor q x y z-r*s
    (A-r • 1)*(A^2-s • A+d • 1)=0 := by
  dsimp only
  let A := alternatingJac3 q x y z
  let s := pencilTrace q x y-r
  let d := pencilMinor q x y z-r*s
  obtain ⟨hfactor,_⟩ := pencil_residual_quad hr0
  have hchar : A.charpoly = (X-C r)*(X^2-C s*X+C d) := by
    apply Polynomial.funext
    intro t
    rw [Matrix.eval_charpoly]
    have hc : (Matrix.scalar (Fin 3) t : Matrix (Fin 3) (Fin 3) ℝ) = t • 1 := by
      ext i j
      by_cases h : i=j <;> simp [Matrix.scalar_apply,Matrix.one_apply,Matrix.smul_apply,h]
    rw [hc,←neg_sub,Matrix.det_neg,Fintype.card_fin]
    change (-1:ℝ)^3 * pencil q x y z t = _
    rw [hfactor]
    simp only [eval_mul,eval_sub,eval_X,eval_C,eval_add,eval_pow]
    ring
  have h := Matrix.aeval_self_charpoly A
  rw [hchar] at h
  simpa only [map_mul,map_sub,map_pow,map_add,aeval_X,aeval_C,
    Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul] using h

#print axioms pencil_residual_quad
#print axioms residual_root_confinement
#print axioms actual_pencil_algebra
end MAIS.CoinLine.Parity.SingleTail
