import KSFullCropCoordinates

namespace KSCrop
open Filter Topology KSRegular KSPin KSLocale
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V Γ)
open KSLevel (Weight)
variable {M : Type} [AddCommGroup M] [Module ℂ M]
    {J : Type} {A : Weight M} {p : V} {i : ℤ}

variable {D : V → J → M →+ M}

def shape (A : Weight M) (D : V → J → M →+ M) (p : V) (i : ℤ) :=
  ∀ x : V → J → M, existsAt p x →
    (∀ᶠ z in 𝓝 p, ∀ j, D z j (x z j)=0) →
    (∀ᶠ z in 𝓝 p, ∀ j, x z j ∈ A i) →
    ∃ y, existsAt p y ∧ (∀ᶠ z in 𝓝 p, ∀ j, y z j ∈ A (i-1)) ∧
      ∀ᶠ z in 𝓝 p, ∀ j, D z j (y z j)=x z j

def solved (S : Model M) (A : Weight M) (d : V → M →+ M) (p : V) (i : ℤ) :=
  ∀ x : V → M, defined p S A i x → (∀ᶠ z in 𝓝 p, d z (x z)=0) →
    ∃ y, defined p S A (i-1) y ∧ ∀ᶠ z in 𝓝 p, d z (y z)=x z

theorem cartesian (h : shape A D p i) :
    solved (each J M) (KSLevel.product (fun _ => A)) (fun z => KSLane.product (D z)) p i := by
  intro x e c
  obtain ⟨y,t,m,r⟩ := h x (e.mono (fun _ q => q.2))
    (c.mono (fun _ q j => congrFun q j)) (e.mono fun _ q => q.1)
  exact ⟨y,m.and t,r.mono (fun _ b => funext b)⟩

theorem direct (h : shape A D p i) :
    solved (simple (J →₀ M)) (KSLevel.total (fun _ => A)) (fun z => KSLane.total (D z)) p i := by
  intro x e c
  obtain ⟨s,w⟩ := (show FiniteAt p x from e.atPt.2).bounded
  have f : existsAt p (fun z j => x z j) := by
    filter_upwards [e] with z a j
    exact (KSRegular.components.mp a.2).2 j
  have closed : ∀ᶠ z in 𝓝 p, ∀ j, D z j (x z j)=0 := by
    filter_upwards [c] with z d j
    rw [←atIndex,d]
    rfl
  obtain ⟨y,t,m,r⟩ := h _ f closed (e.mono fun _ q => q.1)
  refine ⟨fun z => keep s (y z),?_,?_⟩
  · filter_upwards [t,m] with z a b
    exact ⟨selected s b,cropped s a⟩
  filter_upwards [r,w] with z b d
  apply Finsupp.ext
  intro j
  rw [atIndex,keepHere]
  split
  · exact b j
  rw [map_zero,d j ‹_›]

end
end KSCrop