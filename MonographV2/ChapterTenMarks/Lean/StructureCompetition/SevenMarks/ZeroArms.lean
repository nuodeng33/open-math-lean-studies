module

public import StructureCompetition.SevenMarks.PositiveFiber

/-!
# The doubly zero leading pair has a vertical family

SEVEN-MARK-BOUND-CHECK.md §1. When A=B=0 the remaining equation is
2CD′=e. A nonconstant family and a tangent kernel are treated separately,
including the singular zero square.
-/

@[expose] public section
namespace StructureCompetition.SevenMarks
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open StructureCompetition.SignedGluing
open scoped Polynomial
noncomputable section

variable {s : Axes} {r v : Six} {z : Quad} {t : ℝ} {y : Curve} {U : Set Marking}

theorem first_zero (hp : r 0 = 0) (hz : r = Q s z) : z.a = 0 :=
  sq_eq_zero_iff.mp ((square_first hz).1.symm.trans hp)

theorem four_of_zero (h : s.2.2 ≠ 0) (hp : r 0 = 0) (hz : r = Q s z) :
    fourZero s r := by
  have ha := first_zero hp hz
  exact four_of_both h hz (by rw [(square_first hz).2.1,ha];ring)
    (by rw [(square_first hz).2.2,ha];ring)

theorem zero_kernel (ha : z.a = 0) (hb : z.b = 0) (s : Axes) (v : Six) :
    ¬ rigid s z v := by
  intro hr
  by_cases hc : z.c = 0
  · have he : tangent s z ⟨0,0,0,1⟩ = 0 := by
      funext i
      fin_cases i <;> simp [tangent,cross,rowsVector,polar,ha,hb,hc]
    have hf := hr.kernel he
    simp [origin] at hf
  have he : tangent s z ⟨0,0,z.c,-z.d⟩ = 0 := by
    funext i
    fin_cases i <;> simp [tangent,cross,rowsVector,polar,ha,hb]
  exact hc (congrArg Quad.c (hr.kernel he))

def hyperbola (e : ℝ) (n : ℕ) : Quad := ⟨0,0,n+1,e/(2*(n+1))⟩

theorem hyperbola_square (ha : z.a = 0) (hb : z.b = 0) (s : Axes) (n : ℕ) :
    Q s z = Q s (hyperbola (2*z.c*z.d) n) := by
  have hp : 0 < (n:ℝ)+1 := by positivity
  rw [six_Q,six_Q]
  funext i
  fin_cases i <;> simp [hyperbola,ha,hb]
  field_simp

theorem Curve.zero_infinite (hz : y.atRow t = Q y.axes z)
    (ha : z.a = 0) (hb : z.b = 0) : y.markings.Infinite := by
  apply Set.infinite_of_injective_forall_mem
    (f:=fun n : ℕ => (some t,hyperbola (2*z.c*z.d) n))
  · intro n m h
    have he := congrArg (fun p : Marking => p.2.c) h
    simpa [hyperbola] using he
  intro n
  refine ⟨hz.trans (hyperbola_square ha hb _ n),.inr ⟨rfl,.inr ⟨rfl,.inl ?_⟩⟩⟩
  change (0:ℝ) < n+1
  positivity

theorem Curve.zero_positive (hu : y.controlled U) (hz : (some t,z) ∈ U)
    (hp : y.atRow t 0 = 0) : 0 < z.b := by
  have hh : y.atRow t = Q y.axes z ∧ oriented z := hu.1 hz
  have ha := first_zero hp hh.1
  apply lt_of_le_of_ne (hh.2.next ha)
  intro hb
  rcases hu.2 with hf|hr
  · exact Curve.zero_infinite hh.1 ha hb.symm hf
  exact zero_kernel ha hb.symm y.axes (y.velocity t) (hr hz).2

end
end StructureCompetition.SevenMarks
