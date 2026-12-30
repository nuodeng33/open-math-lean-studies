import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace PairedEndpoints
variable {K : Type*} [Field K] [CharZero K]

def parameter (c s x : K) : K := (s+x)*(1-c*s)/(2*s*(1-c*x))

omit [CharZero K] in
theorem left_split (x y : K) :
    let z := x^2 + (1-x^2)*y
    z-x^2 = (1-x^2)*y ∧ 1-z = (1-x^2)*(1-y) := by
  dsimp
  constructor <;> ring

theorem clear (c s x : K) (hs : s ≠ 0) (hx : 1-c*x ≠ 0) :
    parameter c s x * (2*s*(1-c*x)) = (s+x)*(1-c*s) :=
  div_mul_cancel₀ _ (mul_ne_zero (mul_ne_zero (by norm_num) hs) hx)

theorem right_split (c s x : K) (hs : s ≠ 0) (hx : 1-c*x ≠ 0) :
    4*s^2 * parameter c s x * (1-parameter c s x) * (1-c*x)^2 =
      (s^2-x^2)*(1-c^2*s^2) := by
  let p := parameter c s x
  let d := 2*s*(1-c*x)
  have h : p*d = (s+x)*(1-c*s) := clear c s x hs hx
  have l : (1-p)*d = (s-x)*(1+c*s) := by
    rw [sub_mul, h, one_mul]
    unfold d
    ring
  change 4*s^2*p*(1-p)*(1-c*x)^2 = _
  rw [show 4*s^2*p*(1-p)*(1-c*x)^2 = p*d*((1-p)*d) by unfold d; ring, h, l]
  ring

theorem exchange (c s x : K) (hs : s ≠ 0) (hx : 1-c*x ≠ 0) :
    parameter c (-s) x = 1 - parameter c s x := by
  apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (by norm_num : (2:K) ≠ 0) (neg_ne_zero.mpr hs)) hx)
  rw [clear c (-s) x (neg_ne_zero.mpr hs) hx,
    show 2*(-s)*(1-c*x) = -(2*s*(1-c*x)) by ring,
    mul_neg (1-parameter c s x), sub_mul, clear c s x hs hx]
  ring

theorem inverse (c s x : K) (hs : s ≠ 0) (hx : 1-c*x ≠ 0)
    (h : 1-c^2*s^2 ≠ 0) :
    let y := 2*s*parameter c s x
    1-c*s+c*y ≠ 0 ∧ x = (y-s*(1-c*s))/(1-c*s+c*y) := by
  dsimp
  have hv : (1-c*s+c*(2*s*parameter c s x))*(1-c*x) = 1-c^2*s^2 := by
    rw [add_mul, show c*(2*s*parameter c s x)*(1-c*x) = c*(parameter c s x*(2*s*(1-c*x))) by ring,
      clear c s x hs hx]
    ring
  have hn : 1-c*s+c*(2*s*parameter c s x) ≠ 0 :=
    (mul_ne_zero_iff.mp (hv ▸ h : (1-c*s+c*(2*s*parameter c s x))*(1-c*x) ≠ 0)).1
  refine ⟨hn, (eq_div_iff hn).mpr ?_⟩
  have h0 := clear c s x hs hx
  calc
    _ = 2*s*parameter c s x - s*(1-c*s) +
        (s+x)*(1-c*s) - parameter c s x * (2*s*(1-c*x)) := by ring
    _ = _ := by rw [h0]; ring

omit [CharZero K] in
theorem swap (z t : K) (h : z ≠ 1) :
    let z' := z / (z-1)
    1-z' = 1/(1-z) ∧ 1-(1-t)*z' = (1-t*z)/(1-z) := by
  dsimp
  have h1 : z - 1 ≠ 0 := sub_ne_zero.mpr h
  have h2 : 1 - z ≠ 0 := sub_ne_zero.mpr h.symm
  constructor <;> field_simp <;> ring

end PairedEndpoints
