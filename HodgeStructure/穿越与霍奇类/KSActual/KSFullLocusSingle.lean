import KSFullLocusActivation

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

open KSSeed (Period)
open KSKoszul (bottom)
variable (q : Axes) (b : Bool) [FiniteDimensional ℂ M] [Nontrivial M]

theorem sumOne (u : KSSections.Complex (simple (Period →₀ Box M))
    (KSLevel.total (fun _ => KSSlot.single M))
    (fun z => KSLane.total (KSDeflate.onePlain b M (q.f z)))) :
    ¬(KSJet.stalk u p).ExactAt i ↔ i=1 ∧ (labels (q.f p) b).Nonempty := by
  constructor
  · intro h
    by_cases e : i=1
    · refine ⟨e,?_⟩
      by_contra t
      exact h (KSCrop.exactAt u (KSCrop.sumFirst q b (.inr
        (atOne q b (Set.not_nonempty_iff_eq_empty.mp t)))))
    exact (h (KSCrop.exactAt u (KSCrop.sumFirst q b (.inl e)))).elim
  rintro ⟨rfl,j,m⟩
  obtain ⟨x,n⟩ := exists_ne (0:M)
  exact directSum u j (zeroSingle m) (topSingle x) (fun d => n (congrFun d 3))
    (fun z => closeSingle b (q.f z) j x)

theorem allOne (u : KSSections.Complex (each Period (Box M))
    (KSLevel.product (fun _ => KSSlot.single M))
    (fun z => KSLane.product (KSDeflate.onePlain b M (q.f z)))) :
    ¬(KSJet.stalk u p).ExactAt i ↔ i=1 ∧ (labels (q.f p) b).Nonempty := by
  constructor
  · intro h
    by_cases e : i=1
    · refine ⟨e,?_⟩
      by_contra t
      exact h (KSCrop.exactAt u (KSCrop.productFirst q b (.inr
        (atOne q b (Set.not_nonempty_iff_eq_empty.mp t)))))
    exact (h (KSCrop.exactAt u (KSCrop.productFirst q b (.inl e)))).elim
  rintro ⟨rfl,j,m⟩
  obtain ⟨x,n⟩ := exists_ne (0:M)
  exact allLabels u j (zeroSingle m) (topSingle x) (fun d => n (congrFun d 3))
    (fun z l => closeSingle b (q.f z) l x)

end
end KSLocus