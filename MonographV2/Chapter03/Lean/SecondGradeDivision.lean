import StagesB.Grade
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic.Ring

/-! Four residue classes of coefficient constraints, propagated by
the original polynomial operations and division by a monic divisor
whose degree is a multiple of four. -/
namespace MultiplicationBudget.StagesB
open Polynomial
noncomputable section
set_option maxHeartbeats 670000

namespace Grade
variable {R : Type} [CommRing R] (g : Grade R)

theorem good_zero : g.Good 0 := by
  intro i
  rw [coeff_zero]
  exact g.zero _

theorem good_sub {p q : R[X]} (hp : g.Good p) (hq : g.Good q) : g.Good (p-q) := by
  intro i
  rw [coeff_sub,sub_eq_add_neg]
  exact g.add (hp i) (g.neg (hq i))

private theorem good_aux (p q : R[X]) (hp : g.Good p) (hq : g.Good q)
    (hm : q.Monic) (hd : q.natDegree % 4 = 0) :
    g.Good (divModByMonicAux p hm).1 ∧ g.Good (divModByMonicAux p hm).2 := by
  classical
  by_cases h : q.degree ≤ p.degree ∧ p ≠ 0
  · have hle : q.natDegree ≤ p.natDegree := natDegree_le_natDegree h.1
    let z := C p.leadingCoeff * X^(p.natDegree-q.natDegree)
    have hz : g.Good z := g.mono (g.period (by omega) (hp p.natDegree))
    have hr := g.good_sub hp (g.good_mul hq hz)
    have _wf := div_wf_lemma h hm
    have ih := good_aux (p-q*z) q hr hq hm hd
    rw [divModByMonicAux,dite_eq_left h]
    exact ⟨g.good_add hz ih.1,ih.2⟩
  · rw [divModByMonicAux,dite_eq_right h]
    exact ⟨g.good_zero,hp⟩
termination_by p

theorem good_div_mod (p q : R[X]) (hp : g.Good p) (hq : g.Good q)
    (hm : q.Monic) (hd : q.natDegree % 4 = 0) :
    g.Good (p /ₘ q) ∧ g.Good (p %ₘ q) := by
  unfold divByMonic modByMonic
  rw [dite_eq_left hm,dite_eq_left hm]
  exact g.good_aux p q hp hq hm hd

#print axioms good_div_mod
end Grade
end
end MultiplicationBudget.StagesB
