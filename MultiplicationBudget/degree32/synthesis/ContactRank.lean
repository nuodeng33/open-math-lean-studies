import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! Elementary identities for the two constrained Hermite coordinates.  The
dimension, complete-intersection and linear-disjointness arguments are in
contact-audit.md. -/

namespace MF25.ContactRank

variable {K : Type*} [Field K]

def bracket (u v a b : K) : K := u*b-v*a

/-- The x multiplier of the monic quartic has Hermite coordinates
(1, t-g²), after x⁴+gx³ and the lower readouts are discarded. -/
theorem quartic_column (x g t s : K) :
    x*(x^4+g*x^3+t*x^2+s*x) -
      (g*(x^4+g*x^3)+s*x^2) = x^5+(t-g^2)*x^3 := by ring

/-- Adding s times the quartic and t times x² to a higher right factor
translates the Hermite coordinates of its x multiplier by (s,t-g²s). -/
theorem higher_column_difference (x g s t : K) :
    x*(s*(x^4+g*x^3)+t*x^2)-s*g*(x^4+g*x^3) =
      s*x^5+(t-s*g^2)*x^3 := by ring

/-- An octic change by v x⁵+w x³ gives both quotient coordinates freely. -/
theorem octic_variation (v w q r x : K) :
    (q+v)*x^5+(r+w)*x^3-(q*x^5+r*x^3) = v*x^5+w*x^3 := by ring

/-- A nonzero column cannot be collinear with the two quartic test columns. -/
theorem quartic_separation (u v g : K)
    (h0 : bracket u v 1 (-g^2) = 0)
    (h1 : bracket u v 1 (1-g^2) = 0) : u=0 ∧ v=0 := by
  unfold bracket at h0 h1
  have hu : u = 0 := by linear_combination h1-h0
  subst u
  simp at h0
  exact ⟨rfl,h0⟩

/-- Test the origin and two unit changes in a higher right factor. -/
theorem higher_separation (u v g a b : K)
    (h0 : bracket u v a b = 0)
    (h1 : bracket u v a (b+1) = 0)
    (h2 : bracket u v (a+1) (b-g^2) = 0) : u=0 ∧ v=0 := by
  unfold bracket at h0 h1 h2
  have hu : u = 0 := by linear_combination h1-h0
  subst u
  constructor
  · rfl
  · linear_combination h0-h2

/-- The solution line where the H,T minor is a unit.  Cramer's numerators
are given for any third column (c,d), right side (r,s), and line parameter z. -/
theorem line_readout (u v a b c d r s z : K) (h : bracket u v a b ≠ 0) :
    let D := bracket u v a b
    let X := ((r-c*z)*b-a*(s-d*z))/D
    let Y := (u*(s-d*z)-v*(r-c*z))/D
    u*X+a*Y+c*z=r ∧ v*X+b*Y+d*z=s := by
  dsimp only
  generalize he : bracket u v a b = D at *
  constructor <;> field_simp [h] <;> rw [← he] <;> unfold bracket <;> ring

#print axioms quartic_column
#print axioms higher_column_difference
#print axioms octic_variation
#print axioms quartic_separation
#print axioms higher_separation
#print axioms line_readout

end MF25.ContactRank
