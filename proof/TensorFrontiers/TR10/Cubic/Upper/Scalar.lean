module

public import TensorFrontiers.TR10.Cubic.Upper.Arc

/-! Exact degree-three arithmetic of the three ordered slots. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace TensorFrontiers.TR10.Cubic.Upper

def zeta : ℂ := (-1 + (Real.sqrt 3 : ℂ) * Complex.I) / 2
def eta : ℂ := -1 - zeta

theorem zeta_sq : zeta ^ 2 = eta := by
  have hs : (Real.sqrt 3 : ℂ)^2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  unfold eta zeta
  linear_combination (Complex.I^2/4) * hs + (3/4 : ℂ) * Complex.I_sq

theorem eta_sq : eta ^ 2 = zeta := by
  have h := zeta_sq
  unfold eta at *
  linear_combination h

theorem zeta_eta : zeta * eta = 1 := by
  have h := zeta_sq
  unfold eta at *
  linear_combination -h

/-- Truncated multiplication by the exponential of a linear gauge. -/
def shift (t : ℂ) (x : Jet) : Jet :=
  pack (x 0) (x 1 + t*x 0) (x 2 + t*x 1 + t^2/2*x 0)
    (x 3 + t*x 2 + t^2/2*x 1 + t^3/6*x 0)

@[simp] theorem shift_zero (x : Jet) : shift 0 x = x := by
  funext i
  fin_cases i <;> simp [shift, pack]

theorem shift_add (s t : ℂ) (x : Jet) : shift s (shift t x) = shift (s+t) x := by
  funext i
  fin_cases i <;> simp [shift, pack] <;> ring

theorem convolution_shift (s t : ℂ) (x y : Jet) :
    convolution (shift s x) (shift t y) = shift (s+t) (convolution x y) := by
  funext i
  fin_cases i <;> simp [convolution, shift, pack] <;> ring

def turn (r s : ℂ) (x : Jet) : Jet := pack (x 0) (r*x 1) (s*x 2) (x 3)

theorem turn_shift (r s : ℂ) (h : r^2 = s) (hr : r*s = 1) (t : ℂ) (x : Jet) :
    turn r s (shift t x) = shift (r*t) (turn r s x) := by
  have h3 : r^3 = 1 := by rw [show r^3 = r*r^2 by ring, h, hr]
  funext i
  fin_cases i <;> simp [turn, shift, pack]
  · ring
  · rw [mul_pow, h]
    linear_combination -(t*x 1) * h
  · rw [mul_pow, mul_pow, h, h3]
    linear_combination -(t*x 2 + t^2*x 1/2) * hr

/-- Coefficients before symmetric projection. -/
def rotate (x y z : Jet) : Jet :=
  prod3 x (turn zeta eta y) (turn eta zeta z)

theorem rotate_shift (t : ℂ) (x y z : Jet) :
    rotate (shift t x) (shift t y) (shift t z) = rotate x y z := by
  unfold rotate prod3
  rw [turn_shift _ _ zeta_sq zeta_eta, turn_shift _ _ eta_sq (by rw [mul_comm, zeta_eta]),
    convolution_shift, convolution_shift]
  rw [show t + zeta*t + eta*t = 0 by unfold eta; ring, shift_zero]

def stable (x y z : Jet) : ℂ :=
  x 3 * y 0 * z 0 + x 0 * y 3 * z 0 + x 0 * y 0 * z 3 + x 1 * y 1 * z 1

def direct (x y z : Jet) : ℂ :=
  x 2 * y 1 * z 0 + x 0 * y 2 * z 1 + x 1 * y 0 * z 2

/-- The symmetric coefficient is defined over the field of the input. -/
def centre (x y z : Jet) : ℂ := stable x y z - (direct x y z + direct y x z)/2

theorem centre_swap₁ (x y z : Jet) : centre x y z = centre y x z := by
  unfold centre stable direct
  ring

theorem centre_swap₂ (x y z : Jet) : centre x y z = centre x z y := by
  unfold centre stable direct
  ring

theorem rotate_three (x y z : Jet) :
    rotate x y z 3 = stable x y z + zeta*direct x y z + eta*direct y x z := by
  simp [rotate, prod3, turn, convolution, pack, stable, direct]
  linear_combination (x 0 * y 2 * z 1) * eta_sq +
    (x 0 * y 1 * z 2) * zeta_sq + (x 1 * y 1 * z 1) * zeta_eta

theorem centre_of_rotate (x y z : Jet) :
    centre x y z = (rotate x y z 3 + rotate y x z 3) / 2 := by
  rw [rotate_three, rotate_three]
  unfold centre stable direct eta
  ring

/-- The required cancellations are exactly vanishing of this residual. -/
def defect (x y z : Jet) : Jet :=
  rotate x y z - pack 0 0 0 (centre x y z)

theorem defect_shift (t : ℂ) (x y z : Jet) :
    defect (shift t x) (shift t y) (shift t z) = defect x y z := by
  unfold defect
  rw [centre_of_rotate, centre_of_rotate, rotate_shift, rotate_shift]

theorem defect_agree {x y z x' y' z' : Jet}
    (hx : ∀ i : Fin 4, i ≠ 3 → x i = x' i)
    (hy : ∀ i : Fin 4, i ≠ 3 → y i = y' i)
    (hz : ∀ i : Fin 4, i ≠ 3 → z i = z' i) :
    defect x y z = defect x' y' z' := by
  funext i
  fin_cases i <;> simp [defect, rotate, prod3, turn, convolution, pack, centre, stable, direct,
    hx 0 (by decide), hx 1 (by decide), hx 2 (by decide),
    hy 0 (by decide), hy 1 (by decide), hy 2 (by decide),
    hz 0 (by decide), hz 1 (by decide), hz 2 (by decide)]
  ring

theorem defect_vanish {x y z : Jet} (hx : x 0 = 0) (hy : y 0 = 0) (hz : z 0 = 0) :
    defect x y z = 0 := by
  funext i
  fin_cases i <;> simp [defect, rotate, prod3, turn, convolution, pack,
    centre, stable, direct, hx, hy, hz]
  linear_combination (x 1 * y 1 * z 1) * zeta_eta

end TensorFrontiers.TR10.Cubic.Upper
