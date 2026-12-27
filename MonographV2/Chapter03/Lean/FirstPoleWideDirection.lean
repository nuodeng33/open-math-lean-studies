import FirstPoleWideThin
import FirstPoleWideRowUpper

/-! The only two possible directions for a small constant ratio. The contradiction excludes the zero direction and the apparent nonzero quadratic displacement. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 3900000
set_option maxRecDepth 20000


namespace Quartic
variable {K : Type} [Field K]

variable {A : ValuationSubring K} {ω z : K}
variable {T V W L P O : K[X]} {t c s r : K}

variable (h : Window A ω T V W L P O t c s r z)
include h

theorem Window.seventh_limit (m : A.valuation (z^2*c)<1) :
    let v := view A ω V
    let w := view A ω W
    let l := view A ω L
    let p := view A ω P
    let x := red A (z*s)
    let y := red A (z*r/ω)
    directionJ w l-p 11-firstK v w*l 5-directionL v w*l 6+2*x*l 5+2*y*l 6=0 := by
  have k := h.read_seventh.2.symm.trans ((reads.of_lt m).mul h.n_read).2
  simpa only [zero_mul] using k

theorem Window.two_directions [CharZero (ResidueField A)] (m : A.valuation (z^2*c)<1) :
    let v := view A ω V
    let w := view A ω W
    let l := view A ω L
    let p := view A ω P
    let x := red A (z*s)
    let y := red A (z*r/ω)
    3*v 5+2*w 1=0 →
    (w 1=0 → l 5=0 → l 3=p 11 → False) →
    firstK v w=0 ∧ x=0 ∧ directionH v w=0 ∧ directionL v w=3*y ∧
      (w 1≠0 ∧ y≠0 ∨ w 1=0 ∧ v 5=0 ∧ y=0 ∧ l 5≠0) := by
  intro v w l p x y label nf
  obtain ⟨k,b,d,_⟩ := h.tiny_direction m
  have prod : x*y=0 := h.tiny_product m
  have col := h.seventh_limit m
  change firstK v w=3*x at k
  change directionL v w=3*y at b
  change directionJ w l-p 11-firstK v w*l 5-directionL v w*l 6+2*x*l 5+2*y*l 6=0 at col
  have zero (ey : y=0) : w 1=0 ∧ v 5=0 ∧ l 5≠0 := by
    have e : directionL v w=0 := by rw [b,ey,mul_zero]
    obtain ⟨a,f⟩ := split_odd label e
    refine ⟨f,a,?_⟩
    intro g
    apply nf f g
    simpa only [directionJ,ey,e,f,g,mul_zero,zero_mul,sub_zero,add_zero,sub_eq_zero] using col
  have ex : x=0 := by
    by_contra a
    have ey : y=0 := (mul_eq_zero.mp prod).resolve_left a
    exact (zero ey).2.2 (h.small_fifth m a ey (zero ey).1)
  refine ⟨by rw [k,ex,mul_zero],ex,d,b,?_⟩
  by_cases ey : y=0
  · obtain ⟨i,j,r0⟩ := zero ey
    exact Or.inr ⟨i,j,ey,r0⟩
  left
  refine ⟨?_,ey⟩
  intro f
  unfold directionL at b
  have e : y=0 := by linear_combination (label-3*b-8*f)/9
  exact ey e

#print axioms Window.seventh_limit
#print axioms Window.two_directions
end Quartic
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
