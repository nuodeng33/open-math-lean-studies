import EulerStraight481
import OriginalComparison481
import Ch4Geom.L019

/-! The actual bundle pair, with the same integral orientation system as
the obstruction group.  The conclusion applies to every relative class.
In particular its proof requires no choice of Thom class or orientation. -/
namespace MultiplicationBudget.DropUnion.Twisted481.Euler
open CategoryTheory CategoryTheory.Limits HomologicalComplex
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 3000

theorem independent_section (s t : RelativeSection) : s.pullback = t.pullback :=
  s.same_pullback t actual_base_vanishing

theorem nonzero_section_of_even (h : Even OrderedB.N) :
    ∃ w : RelativeSection, ∀ x, w.value x ≠ 0 := by
  obtain ⟨w,hc,hp,hd,hn⟩ := actual_nonvanishing_section_if_B_even h
  exact ⟨⟨w,hc,hp,fun x hx => hd x hx.2⟩,hn⟩

theorem pullback_zero_of_even (h : Even OrderedB.N) (s : RelativeSection) :
    s.pullback = 0 := by
  obtain ⟨w,hn⟩ := nonzero_section_of_even h
  exact (independent_section s w).trans (w.vanishing hn)

theorem all_relative_classes_vanish (h : Even OrderedB.N)
    (s : RelativeSection) (u : total25) : s.pullback u = 0 := by
  rw [pullback_zero_of_even h s]
  rfl

theorem explicit_relative_pullback (h : Even OrderedB.N)
    (w : Plane → E32) (hc : Continuous w)
    (hp : ∀ x, matVec33 x.val (w x) = 0)
    (hd : ∀ x, x.val ∈ Gr8Pi31 → w x = e32)
    (u : total25) :
    RelativeSection.pullback ⟨w,hc,hp,fun x hx => hd x hx.2⟩ u = 0 :=
  all_relative_classes_vanish h _ _

#print axioms independent_section
#print axioms nonzero_section_of_even
#print axioms pullback_zero_of_even
#print axioms all_relative_classes_vanish
#print axioms explicit_relative_pullback
end
end MultiplicationBudget.DropUnion.Twisted481.Euler
