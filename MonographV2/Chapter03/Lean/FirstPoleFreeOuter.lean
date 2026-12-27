import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-! Necessary equations in the second direction. The last two balances are homogeneous, so they remain valid when the chosen denominator dominates the product of both scales. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail.Quartic.Horizontal
set_option maxHeartbeats 3000000
set_option maxRecDepth 28000

variable {K : Type} [Field K] [CharZero K]

theorem quadratic {d p j : K} (hp : p=2*d^2-4*d/3)
    (hj : j=p+2*d+10/3) (q : 3*d^2+d+5≠0) : j≠0 := by
  intro e
  apply q
  linear_combination 3*(e-hj-hp)/2

theorem quartic {d p j : K} (hp : p=2*d^2-4*d/3)
    (hj : j=p+2*d+10/3)
    (he : p*j=(-2/3)*(4*d^2+2*j-p+8*d/3)) :
    9*d^4-3*d^3+22*d^2-2*d+10=0 := by
  rw [hj,hp] at he
  linear_combination 9*he/4

theorem last_ratio {E V D : K} (h : 3*E/4-V=D)
    (k : -17*D/4+29*E/24+17*V/36=0) :
    E=136*D/45 ∧ V=19*D/15 := by
  have a : E=136*D/45 := by linear_combination (17*h/36+k)*16/25
  exact ⟨a,by linear_combination 3*a/4-h⟩

theorem last_obstruction {E V D : K} (h : 3*E/4-V=D)
    (k : -17*D/4+29*E/24+17*V/36=0) (nz : E≠0 ∨ V≠0 ∨ D≠0) :
    D≠0 ∧ E≠0 ∧ V≠0 ∧ E≠6*D := by
  obtain ⟨a,b⟩ := last_ratio h k
  have nd : D≠0 := by
    intro z
    rw [z,mul_zero,zero_div] at a b
    exact nz.elim (fun f => f a) (fun i => i.elim (fun f => f b) (fun f => f z))
  refine ⟨nd,?_,?_,?_⟩
  · intro z
    apply nd
    linear_combination 45*(z-a)/136
  · intro z
    apply nd
    linear_combination 15*(z-b)/19
  intro z
  apply nd
  linear_combination 45*(a-z)/134

#print axioms quadratic
#print axioms quartic
#print axioms last_ratio
#print axioms last_obstruction
end MultiplicationBudget.BReflection.GeometricMass.Tail.Quartic.Horizontal
