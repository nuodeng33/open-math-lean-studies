import KSFullVanishingBoth

namespace KSLocus
open Filter Topology KSLocale KSRegular KSPin
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V Γ)
open KSLevel (Weight)
open KSSeed (Period)
open KSKoszul (Box Both)
open KSUniform (onSheet labels both)
variable {J M : Type} [AddCommGroup M] [Module ℂ M]
    {S : Model M} {A : Weight M} {X : V → M →+ M}
    {p : V} {i : ℤ}

theorem shrinking (p : V) (b : Bool) (v : J → Period) :
    ∀ᶠ z in 𝓝 0, onSheet (z+p) b v ⊆ onSheet p b v := by
  filter_upwards [KSUniform.nearby p (KSUnary.first b) (fun j => (v j).1),
    KSUniform.nearby p (KSUnary.second b) (fun j => (v j).2)] with z l r
  intro j e
  have s := KSUniform.value p b v j z
  rw [show KSSingle.coords b (z+p) = KSSeed.displacement (v j) from e,sub_self] at s
  rw [KSUniform.onSheetEq]
  exact ⟨Classical.byContradiction (fun h => l j h (congrArg Prod.fst s)),
    Classical.byContradiction (fun h => r j h (congrArg Prod.snd s))⟩

theorem atOne (q : Axes) (b : Bool) (e : labels (q.f p) b=∅) :
    ∀ᶠ z in 𝓝 p, labels (q.f z) b=∅ := by
  filter_upwards [(toOrigin q p).eventually (shrinking (q.f p) b id)] with z s
  rw [center,sub_add_cancel] at s
  exact Set.eq_empty_iff_forall_notMem.mpr (fun j h => by
    have f : j ∈ labels (q.f p) b := s h
    rw [e] at f; exact f)

theorem atBoth (q : Axes) (e : both (q.f p)=∅) :
    ∀ᶠ z in 𝓝 p, both (q.f z)=∅ := by
  filter_upwards [(toOrigin q p).eventually (shrinking (q.f p) false (Prod.fst (β:=Period))),
    (toOrigin q p).eventually (shrinking (q.f p) true (Prod.snd (α:=Period)))] with z s t
  rw [center,sub_add_cancel] at s t
  exact Set.eq_empty_iff_forall_notMem.mpr (fun j h => by
    have f : j ∈ both (q.f p) := ⟨s h.1,t h.2⟩
    rw [e] at f; exact f)

end
end KSLocus