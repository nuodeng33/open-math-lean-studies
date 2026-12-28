import OrderedDegreeEven
import EulerIndex481

/-! The ordered parity computation discharges the evenness assumption on
the actual union, for the point indices and for every relative pullback. -/
namespace MultiplicationBudget.DropUnion.Twisted481.Euler
open CategoryTheory Filter Topology Set
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 62000

theorem actual_index_and_pullback :
    (∀ s : RelativeSection, ∀ u : total25, s.pullback u = 0) ∧
    ∃ (p : E32) (F : Finset Plane) (s : RelativeSection),
      0 < p (Fin.last 32) ∧ AlgebraicIndependent ℚ p ∧
      p ∉ closure (outputCone actualFrontierUnion) ∧
      (∀ R, R ∈ F ↔ collarSection p R.val = 0 ∧ R.val ∈ OmegaB) ∧
      (∀ R, s.value R = 0 ↔ R ∈ F) ∧ (∃ a, IndexFamily s F a) ∧
      ∀ a, IndexFamily s F a → (∑ R ∈ F, a R) = 0 :=
  even_index_and_pullback BReflection.Semilinear.ordered_B_degree_even

theorem actual_pullback (w : Plane → E32) (hc : Continuous w)
    (hp : ∀ x, matVec33 x.val (w x) = 0)
    (hd : ∀ x, x.val ∈ Gr8Pi31 → w x = e32)
    (u : total25) :
    RelativeSection.pullback ⟨w,hc,hp,fun x hx => hd x hx.2⟩ u = 0 :=
  explicit_relative_pullback BReflection.Semilinear.ordered_B_degree_even w hc hp hd u

#print axioms actual_index_and_pullback
#print axioms actual_pullback
end
end MultiplicationBudget.DropUnion.Twisted481.Euler
