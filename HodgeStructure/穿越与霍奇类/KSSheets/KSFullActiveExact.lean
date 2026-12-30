import KSFullActiveSupport

namespace KSActive
open KSUniform KSKoszul
open scoped Matrix Manifold ContDiff
noncomputable section

open KSGerm (V)
open KSSeed (Period)
open KSDeck (Γ)
variable {J : Type} {A B : Type} [CommRing A] [CommRing B]

open Filter Topology
open KSSummand (Small spot)

def vanishes (a : V → Set J) (p : V) (u : R J) :=
  ∃ x, ∃ q : uniform x, mk q = u ∧ ∀ᶠ z in 𝓝 0, ∀ m ∈ a (z+p), x z m = 0

theorem vanishesIff (a : V → Set J) (p : V) {x : V → J → ℂ} (q : uniform x) :
    vanishes a p (mk q) ↔ ∀ᶠ z in 𝓝 0, ∀ m ∈ a (z+p), x z m=0 := by
  constructor
  · rintro ⟨y,r,u,k⟩
    filter_upwards [equal.mp u,k] with z hz t
    rwa [←hz]
  exact fun h => ⟨x,q,rfl,h⟩

theorem singleCondition (b : Bool) (p : V) (u : R Period) :
    (∀ m ∈ labels p b, ideal (current b) (proj m u)) ↔
      vanishes (fun y => labels y b) p u := by
  obtain ⟨x,q,rfl⟩ := presents u
  rw [vanishesIff,oneCheck]

theorem pairCondition (p : V) (u : R Γ) :
    (∀ m ∈ both p, KSKoszul.combined KSGerm.f KSGerm.g (proj m u)) ↔
      vanishes both p u := by
  obtain ⟨x,q,rfl⟩ := presents u
  rw [vanishesIff,jointCheck]

theorem singleExact (p : V) (b : Bool) :
    (∀ x : Box (R Period), D (singlePair p b) x=0 →
      ((∃ y, D (singlePair p b) y=x) ↔ vanishes (fun y => labels y b) p (x 3))) ∧
    (∀ x : Box (Small Period (R Period)), D (singlePair p b) x=0 →
      ((∃ y, D (singlePair p b) y=x) ↔ vanishes (fun y => labels y b) p (x 3).val)) :=
  ⟨fun x k => (singleZero _ _ x k).trans (singleCondition _ _ _),
    fun x k => (oneAll _ _ x k).trans (singleCondition _ _ _)⟩

theorem pairedExact (p : V) :
    (∀ x : Both (R Γ), product (f p) (g p) x=0 →
      ((∃ y, product (f p) (g p) y=x) ↔ vanishes both p (x 3 3))) ∧
    (∀ x : Both (Small Γ (R Γ)), product (f p) (g p) x=0 →
      ((∃ y, product (f p) (g p) y=x) ↔ vanishes both p (x 3 3).val)) :=
  ⟨fun x k => (doubleZero _ x k).trans (pairCondition _ _),
    fun x k => (pairAll _ x k).trans (pairCondition _ _)⟩

end
end KSActive