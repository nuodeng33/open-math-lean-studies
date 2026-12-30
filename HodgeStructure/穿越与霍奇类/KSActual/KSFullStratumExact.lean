import KSFullStratumSections

namespace KSStratum
open Filter Topology KSRegular KSPin KSLocale KSResolve
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V Γ)
open KSLevel (Weight)
open KSSeed (Period)
open KSKoszul (Box Both)
open KSUniform (labels both)
open scoped Classical
variable {J M W : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup W] [Module ℂ W]
    {p : V} {i : ℤ} {A : Weight M} {D : V → J → M →+ M}

structure Chart (s : Slice J M W) (A : Weight M) (D : V → J → M →+ M) (i : ℤ) : Prop where
  zero : ∀ z, ∀ j ∈ s.here z, ∀ x, D z j x=0
  top : ∀ z j x, x ∈ A i → D z j x=0
  other : ∀ j : ℤ, j≠i → ∀ p, KSCrop.shape A D p j
  solve : ∀ (p : V) (x : V → J → M), existsAt p x →
    (∀ᶠ z in 𝓝 p, ∀ j ∈ s.here z, s.evaluate (x z j)=0) →
    (∀ᶠ z in 𝓝 p, ∀ j, x z j ∈ A i) →
    ∃ y, existsAt p y ∧ (∀ᶠ z in 𝓝 p, ∀ j, y z j ∈ A (i-1)) ∧
      ∀ᶠ z in 𝓝 p, ∀ j, D z j (y z j)=x z j

variable {s : Slice J M W}

theorem chartOut (h : Chart s A D i) :
    ExactRead (each J M) (KSLevel.product (fun _ => A))
      (fun z => KSLane.product (D z)) (readOut s) i := by
  refine ⟨?_,?_,fun j m p => KSCrop.cartesian (h.other j m p),?_⟩
  · intro z x
    by_cases t : (s.here z).Nonempty
    · rw [outAt s z t.choose_spec]
      exact (congrArg s.evaluate (h.zero z _ t.choose_spec (x _))).trans (map_zero _)
    rw [(outside s z t).1]
    rfl
  · intro z x b
    exact funext fun j => h.top z j (x j) (b j)
  intro p x b c
  have f : ∀ᶠ z in 𝓝 p, ∀ j ∈ s.here z, s.evaluate (x z j)=0 := by
    filter_upwards [c] with z e j t
    exact (outAt s z t (x z)).symm.trans e
  obtain ⟨y,t,v,w⟩ := h.solve p x (b.mono fun _ m => m.2) f (b.mono fun _ m => m.1)
  exact ⟨y,v.and t,w.mono (fun _ m => funext m)⟩

end
end KSStratum