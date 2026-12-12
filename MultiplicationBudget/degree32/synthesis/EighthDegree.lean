import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace MF25.EighthDegree

variable {R : Type*} [CommRing R]

def D (a u v : R) := 2*a*u - 3*v
def H (a b u v h r : R) := 3*h - b*u + D a u v*r
def K (a b u v h r : R) := a*h + D a u v*r*(a-r) + (v-a*u)*b
def S (a b r : R) := 3*r^2 - 2*a*r + b

/-- Compatibility identities independent of the three input equations. -/
theorem compatibility (a b u v h r : R) :
    3*K a b u v h r - a*H a b u v h r = -D a u v*S a b r ∧
    3*(h + r^2*u - r*v) - u*S a b r = H a b u v h r := by
  unfold K H D S
  constructor <;> ring

/-- Eliminate j, keeping the equations valid even when a denominator vanishes. -/
theorem eliminate {j n u a k v r b h : R}
    (e₁ : j + 2*n = u)
    (e₂ : j*(a-k) + n*(a+k) = v)
    (e₃ : j*r*(a-k-r) + n*(b-r*(a-k-r)) = h) :
    (3*k-a)*n = v-u*(a-k) ∧
    H a b u v h r*k = K a b u v h r ∧
    S a b r*n = h+r^2*u-r*v := by
  have hn : (3*k-a)*n = v-u*(a-k) := by
    linear_combination e₂ - (a-k)*e₁
  have hs : S a b r*n = h+r^2*u-r*v := by
    unfold S
    linear_combination e₃ + r^2*e₁ - r*e₂
  refine ⟨hn, ?_, hs⟩
  unfold H K D
  unfold S at hs
  linear_combination (3*r^2 - 2*a*r + b)*hn - (3*k-a)*hs

/-- Recover both coordinates over a field on the common nonvanishing locus. -/
theorem recover {F : Type*} [Field F] {j n u a k v r b h : F}
    (e₁ : j + 2*n = u)
    (e₂ : j*(a-k) + n*(a+k) = v)
    (e₃ : j*r*(a-k-r) + n*(b-r*(a-k-r)) = h)
    (hH : H a b u v h r ≠ 0) (hS : S a b r ≠ 0) :
    k = K a b u v h r / H a b u v h r ∧ n = (h+r^2*u-r*v) / S a b r := by
  obtain ⟨_, hk, hn⟩ := eliminate e₁ e₂ e₃
  exact ⟨(eq_div_iff hH).mpr ((mul_comm _ _).trans hk),
         (eq_div_iff hS).mpr ((mul_comm _ _).trans hn)⟩

/-- Conversely, the two fractions and j = u - 2*n solve all three equations.
Only S needs cancellation after the two denominator equations are supplied. -/
theorem reconstruct {F : Type*} [Field F] {j n u a k v r b h : F}
    (hj : j = u - 2*n) (hk : H a b u v h r*k = K a b u v h r)
    (hn : S a b r*n = h+r^2*u-r*v) (hS : S a b r ≠ 0) :
    j + 2*n = u ∧ j*(a-k) + n*(a+k) = v ∧
    j*r*(a-k-r) + n*(b-r*(a-k-r)) = h := by
  have e₁ : j + 2*n = u := by linear_combination hj
  unfold H K D at hk
  unfold S at hn hS
  have e₂ : j*(a-k) + n*(a+k) = v := by
    apply mul_left_cancel₀ hS
    linear_combination hk + (3*k-a)*hn + (3*r^2 - 2*a*r + b)*(a-k)*e₁
  refine ⟨e₁, e₂, ?_⟩
  linear_combination hn - r^2*e₁ + r*e₂

#print axioms reconstruct
#print axioms compatibility
#print axioms eliminate
#print axioms recover

end MF25.EighthDegree
