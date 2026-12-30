import KSFullResidueSpan

namespace KSResidue
open CategoryTheory KSPin KSJet
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V)
open KSLevel (Weight)
open KSRegular (simple)
variable {M : Type} [AddCommGroup M] [Module ℂ M] {A : Weight M}
    {X : V → M →+ M} {p : V} {i : ℤ} {L : Object p}

def framed (L : Object p) (i : ℤ) (n : ℕ) :=
  Nonempty (Module.Basis (Fin n) (R p) (L.X i))

theorem enough {n : ℕ} (g : framed L i n) : admits L i n := by
  obtain ⟨b⟩ := g
  exact ⟨b,b.span_eq⟩

theorem frame [FiniteDimensional ℂ M] (u : KSSections.Complex (simple M) A X) (p : V)
    (i : ℤ) : framed (stalk u p) i (Module.finrank ℂ (A i)) :=
  ⟨KSBlade.basis (Module.finBasis ℂ (A i)) p⟩

end
end KSResidue