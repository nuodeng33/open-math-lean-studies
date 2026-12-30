import KSFullResidueHomotopy

namespace KSResidue
open CategoryTheory KSPin KSJet
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V)
open KSLevel (Weight)
open KSRegular (simple)
variable {M : Type} [AddCommGroup M] [Module ℂ M] {A : Weight M}
    {X : V → M →+ M} {p : V} {i : ℤ} {L : Object p}

/-- The number of generators is measured before passing to the residue field. -/
def admits (L : Object p) (i : ℤ) (n : ℕ) :=
  ∃ a : Fin n → L.X i, Submodule.span (R p) (Set.range a) = ⊤

theorem descend {N : Type} [AddCommGroup N] [Module ℂ N] {n : ℕ}
    (g : (L.X i) →ₛₗ[evaluate p] N) (e : Function.Surjective g) (w : admits L i n) :
    Module.finrank ℂ N ≤ n := by
  obtain ⟨a,t⟩ := w
  have s : Submodule.span ℂ (Set.range (g ∘ a))=⊤ := by
    apply top_unique
    intro y hy
    clear hy
    obtain ⟨x,rfl⟩ := e y
    have h : x ∈ Submodule.span (R p) (Set.range a) := by rw [t]; trivial
    induction h using Submodule.span_induction with
    | mem _ f =>
      obtain ⟨j,rfl⟩ := f
      exact Submodule.subset_span ((Set.mem_range_self (f:=g ∘ a)) j)
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ c d => rw [map_add]; exact Submodule.add_mem _ c d
    | smul _ _ _ c => rw [map_smulₛₗ]; exact Submodule.smul_mem _ _ c
  have q : Module.finrank ℂ (Submodule.span ℂ (Set.range (g ∘ a))) ≤ Fintype.card (Fin n) :=
    finrank_range_le_card _
  rwa [s,finrank_top,Fintype.card_fin] at q

theorem lower (u : KSSections.Complex (simple M) A X) (h : ∀ x, X p x=0)
    (a : stalk u p ⟶ L) (b : L ⟶ stalk u p) (t : Homotopy (a ≫ b) (𝟙 _))
    {n : ℕ} (w : admits L i n) : Module.finrank ℂ (A i) ≤ n :=
  descend _ (surviving u h a b t i) w

end
end KSResidue