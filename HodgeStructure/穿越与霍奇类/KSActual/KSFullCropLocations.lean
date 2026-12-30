import KSFullCropAnnotations

namespace KSCrop
open Filter Topology KSRegular KSPin KSLocale
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V Γ)
open KSLevel (Weight)
variable {M : Type} [AddCommGroup M] [Module ℂ M]
    {J : Type} {A : Weight M} {p : V} {i : ℤ}

open KSSeed (Period)
open KSUniform (labels both)
open KSKoszul (Box Both)
variable (q : Axes)

theorem oneRow [FiniteDimensional ℂ M] (b : Bool)
    (t : i≠1 ∨ ∀ᶠ z in 𝓝 p, labels (q.f z) b=∅) :
    shape (KSSlot.single M) (fun z => KSDeflate.onePlain b M (q.f z)) p i := by
  intro x m e g
  apply singleMove q p i b m e _ g
  rcases t with v | v
  · filter_upwards [g] with z u j _
    exact u j 3 (by change (1:ℤ) ≠ i;omega)
  filter_upwards [v] with z h j d
  rw [h] at d
  exact d.elim

theorem bothRows (t : i≠2 ∨ ∀ᶠ z in 𝓝 p, both (q.f z)=∅) :
    shape (KSSlot.paired ℂ) (fun z => KSDeflate.doublePlain (q.f z)) p i := by
  intro x m e g
  apply pairMove q p i m e _ g
  rcases t with v | v
  · filter_upwards [g] with z u j _
    exact KSSlot.access.mp (u j) 3 3 (by change (2:ℤ) ≠ i;omega)
  filter_upwards [v] with z h j d
  rw [h] at d
  exact d.elim

end
end KSCrop