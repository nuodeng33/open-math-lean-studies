import KSFullLocaleAxes

namespace KSLocale
open Filter Topology KSRegular
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V Γ)
open KSSeed (Period)
open KSKoszul (Box Both)
open KSUniform (both labels)
variable {M : Type} [AddCommGroup M] [Module ℂ M]
    {J : Type}

variable (q : Axes) (p : V)

def existsAt (p : V) (x : V → J → M) :=
  ∀ᶠ z in 𝓝 p, ∀ j, FiniteAt z (fun w => x w j)

theorem inward {x : V → J → M} (h : existsAt p x) :
    KSSpecialize.regular (x ∘ localAt q p) := by
  filter_upwards [(toPoint q p).eventually h] with z w j
  exact FiniteAt.pre (away q p) (w j)

theorem outward {x : V → J → M} (h : KSSpecialize.regular x) :
    existsAt p (x ∘ center q p) := by
  filter_upwards [(toOrigin q p).eventually h] with z w j
  exact FiniteAt.pre (back q p) (w j)

theorem crossing {r : V → J → M →+ M} {x : V → J → M}
    (h : ∃ y, KSSpecialize.regular y ∧ ∀ᶠ z in 𝓝 0, ∀ j,
      r (z+q.f p) j (y z j)=x (localAt q p z) j) :
    ∃ y, existsAt p y ∧ ∀ᶠ z in 𝓝 p, ∀ j, r (q.f z) j (y z j)=x z j := by
  obtain ⟨y,v,w⟩ := h
  refine ⟨_,outward q p v,?_⟩
  filter_upwards [(toOrigin q p).eventually w] with z t j
  have d := t j
  rw [←read,restore] at d
  exact d

end
end KSLocale