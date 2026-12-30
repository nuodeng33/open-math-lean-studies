import KSFullStratumExact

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

open KSCrop (keep keepHere cropped atIndex selected)
variable {s : Slice J M W}

theorem chartIn (h : Chart s A D i) :
    ExactRead (simple (J →₀ M)) (KSLevel.total (fun _ => A))
      (fun z => KSLane.total (D z)) (readIn s) i := by
  refine ⟨?_,?_,fun j m p => KSCrop.direct (h.other j m p),?_⟩
  · intro z x
    by_cases t : (s.here z).Nonempty
    · rw [inAt s z t.choose_spec,atIndex,h.zero z _ t.choose_spec,map_zero]
    rw [(outside s z t).2]
    rfl
  · intro z x b
    apply Finsupp.ext
    intro j
    rw [atIndex,h.top z j _ (b j)]
    rfl
  intro p x b c
  obtain ⟨l,r⟩ := (show FiniteAt p x from b.atPt.2).bounded
  have f : ∀ᶠ z in 𝓝 p, ∀ j ∈ s.here z, s.evaluate (x z j)=0 := by
    filter_upwards [c] with z e j t
    exact (inAt s z t (x z)).symm.trans e
  have m : existsAt p (fun z j => x z j) := by
    filter_upwards [b] with z e j
    exact (components.mp e.2).2 j
  obtain ⟨y,t,v,w⟩ := h.solve p _ m f (b.mono fun _ e => e.1)
  refine ⟨fun z => keep l (y z),?_,?_⟩
  · filter_upwards [t,v] with z a d
    exact ⟨selected l d,cropped l a⟩
  filter_upwards [w,r] with z a d
  apply Finsupp.ext
  intro j
  rw [atIndex,keepHere]
  split
  · exact a j
  rw [map_zero,d j ‹_›]

end
end KSStratum