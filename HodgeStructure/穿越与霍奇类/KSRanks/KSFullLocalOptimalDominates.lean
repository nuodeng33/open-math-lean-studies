import KSFullLocalOptimalZero

namespace KSLocalOptimal
open CategoryTheory CategoryTheory.Limits KSJet KSResidue KSLocalSize DerivedCategory
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V)
open KSLevel (Weight)
open KSRegular (simple)
open scoped KSProbe
variable {M : Type} [AddCommGroup M] [Module ℂ M] {A : Weight M}
    {X : V → M →+ M} {p : V} {i n : ℤ} {K L : Object p}

def dominates (L K : Object p) :=
  ∃ f : Q.obj K ⟶ Q.obj L, ∃ g : Q.obj L ⟶ Q.obj K, f ≫ g = 𝟙 _

theorem along (e : HomotopyEquiv K L) : Nonempty (Q.obj K ≅ Q.obj L) := by
  have : QuasiIso e.hom := e.quasiIso_hom
  exact ⟨asIso (Q.map e.hom)⟩

theorem transport {T : Object p} (e : Q.obj K ≅ Q.obj T) (w : dominates L K) :
    dominates L T := by
  obtain ⟨f,g,u⟩ := w
  refine ⟨e.inv ≫ f,g ≫ e.hom,?_⟩
  rw [Category.assoc,←Category.assoc f,u,Category.id_comp,e.inv_hom_id]

theorem controls (u : KSSections.Complex (simple M) A X) (h : ∀ x, X p x=0)
    [(stalk u p).IsKProjective] [L.IsKProjective] (w : dominates L (stalk u p))
    {m : ℕ} (v : admits L i m) : Module.finrank ℂ (A i) ≤ m := by
  obtain ⟨a,b,e⟩ := w
  obtain ⟨f,g,⟨d⟩⟩ := KSResidue.retract _ _ e
  exact KSResidue.lower u h f g d v

end
end KSLocalOptimal