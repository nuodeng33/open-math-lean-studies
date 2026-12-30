import KSFullCropExact

namespace KSCrop
open Filter Topology KSRegular KSPin KSLocale
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V Γ)
open KSLevel (Weight)
variable {M : Type} [AddCommGroup M] [Module ℂ M]
    {J : Type} {A : Weight M} {p : V} {i : ℤ}

open KSKoszul (Both Box)
open KSSeed (Period)
variable (q : Axes)

theorem sumFirst [FiniteDimensional ℂ M] (b : Bool)
    (t : i≠1 ∨ ∀ᶠ z in 𝓝 p, KSUniform.labels (q.f z) b=∅) :
    solved (simple (Period →₀ Box M)) (KSLevel.total (fun _ => KSSlot.single M))
      (fun z => KSLane.total (KSDeflate.onePlain b M (q.f z))) p i :=
  direct (oneRow q b t)

theorem productFirst [FiniteDimensional ℂ M] (b : Bool)
    (t : i≠1 ∨ ∀ᶠ z in 𝓝 p, KSUniform.labels (q.f z) b=∅) :
    solved (each Period (Box M)) (KSLevel.product (fun _ => KSSlot.single M))
      (fun z => KSLane.product (KSDeflate.onePlain b M (q.f z))) p i :=
  cartesian (oneRow q b t)

theorem sumBoth (t : i≠2 ∨ ∀ᶠ z in 𝓝 p, KSUniform.both (q.f z)=∅) :
    solved (simple (Γ →₀ Both ℂ)) (KSLevel.total (fun _ => KSSlot.paired ℂ))
      (fun z => KSLane.total (KSDeflate.doublePlain (q.f z))) p i :=
  direct (bothRows q t)

theorem productBoth (t : i≠2 ∨ ∀ᶠ z in 𝓝 p, KSUniform.both (q.f z)=∅) :
    solved (each Γ (Both ℂ)) (KSLevel.product (fun _ => KSSlot.paired ℂ))
      (fun z => KSLane.product (KSDeflate.doublePlain (q.f z))) p i :=
  cartesian (bothRows q t)

theorem plain (M : Type) [AddCommGroup M] [Module ℂ M] (t : i≠0) :
    solved (simple M) (KSSlot.base M) (fun _ => 0) p i := by
  intro x e _
  refine ⟨_,allConst p (simple M) (0 : KSSlot.base M (i-1)),?_⟩
  filter_upwards [e] with z y
  exact (y.1 t).symm

end
end KSCrop