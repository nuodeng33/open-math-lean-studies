/-! Local operators and projection to a faithful phase. -/
namespace ArcPrym
variable {R : Type} [Lean.Grind.Field R]

theorem faithful (c x y : R) (hc : c ≠ 0) (h : x ≠ y) :
    c*x-c*y ≠ 0 := by grind

theorem disk_loop (a x y : R) (ha : a ≠ 1) (h : x ≠ y) :
    (1-a)*x-(1-a)*y ≠ 0 :=
  faithful (1-a) x y (by grind) h

theorem two_fibers (a b t : R) (ha : a ≠ 1) (hab : a*b=1) (ht : t≠0) :
    t*(1-a)*(1-b) ≠ 0 := by grind

theorem undivided (i j x y : R) (hj : j ≠ 1) (hx : x ≠ 0) (hy : y=0) :
    (j-1)*x-(i-1)*y ≠ 0 := by grind

theorem first_term (x y u v i j f : R) (hu : u-1=f*i) (hv : v-1=f*j) :
    (1-u)*(x+u*y)+u*v*x - x = f*(u*(j*x-i*y)) ∧
    (1-v)*(x+u*y)+u*v*y - y = -f*(j*x-i*y) := by grind

theorem phase_test (z h k : R)
    (hz : z ≠ 0) (hh : h ≠ 0) (hk : k ≠ h) :
    -z-z*(1/h)*(-k) ≠ 0 := by
  have e : -z-z*(1/h)*(-k)=z*(k/h-1) := by grind
  rw [e]
  grind

theorem excluded_color (x y z : R)
    (hx : x ≠ 0) (hz : z≠0) :
    (-z-z*(1/x)*(-y)=0) ↔ y=x := by
  constructor
  · intro h
    by_cases he : y=x
    · exact he
    · exact False.elim (phase_test z x y hz hx he h)
  · intro h
    grind

theorem conjugation {S : Type} [Lean.Grind.Ring S]
    (a b t lhs rhs : S) (h : lhs-1=t*rhs) (hinv : a*b=1) (ht : a*t=t*a) :
    a*lhs*b-1=t*(a*rhs*b) := by
  calc
    a*lhs*b-1 = a*lhs*b-a*b := by rw [hinv]
    _ = a*(lhs-1)*b := by grind
    _ = a*t*rhs*b := by rw [h]; grind
    _ = t*(a*rhs*b) := by rw [ht]; grind

end ArcPrym
