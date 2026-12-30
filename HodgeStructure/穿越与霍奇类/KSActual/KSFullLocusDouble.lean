import KSFullLocusSingle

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

open KSKoszul (bottom)
variable (q : Axes)

theorem sumBoth (u : KSSections.Complex (simple (Γ →₀ Both ℂ))
    (KSLevel.total (fun _ => KSSlot.paired ℂ))
    (fun z => KSLane.total (KSDeflate.doublePlain (q.f z)))) :
    ¬(KSJet.stalk u p).ExactAt i ↔ i=2 ∧ (both (q.f p)).Nonempty := by
  constructor
  · intro h
    by_cases e : i=2
    · refine ⟨e,?_⟩
      by_contra t
      exact h (KSCrop.exactAt u (KSCrop.sumBoth q (.inr
        (atBoth q (Set.not_nonempty_iff_eq_empty.mp t)))))
    exact (h (KSCrop.exactAt u (KSCrop.sumBoth q (.inl e)))).elim
  rintro ⟨rfl,j,m⟩
  exact directSum u j (zeroPair m) topPair
    (fun d => one_ne_zero (congrFun (congrFun d 3) 3)) (fun z => closeDouble (q.f z) j)

theorem allBoth (u : KSSections.Complex (each Γ (Both ℂ))
    (KSLevel.product (fun _ => KSSlot.paired ℂ))
    (fun z => KSLane.product (KSDeflate.doublePlain (q.f z)))) :
    ¬(KSJet.stalk u p).ExactAt i ↔ i=2 ∧ (both (q.f p)).Nonempty := by
  constructor
  · intro h
    by_cases e : i=2
    · refine ⟨e,?_⟩
      by_contra t
      exact h (KSCrop.exactAt u (KSCrop.productBoth q (.inr
        (atBoth q (Set.not_nonempty_iff_eq_empty.mp t)))))
    exact (h (KSCrop.exactAt u (KSCrop.productBoth q (.inl e)))).elim
  rintro ⟨rfl,j,m⟩
  exact allLabels u j (zeroPair m) topPair
    (fun d => one_ne_zero (congrFun (congrFun d 3) 3)) (fun z => closeDouble (q.f z))

theorem constantSpace [Nontrivial M]
    (u : KSSections.Complex (simple M) (KSSlot.base M) (fun _ => 0)) :
    ¬(KSJet.stalk u p).ExactAt i ↔ i=0 := by
  constructor
  · exact fun h => Classical.byContradiction fun e => h (KSCrop.exactAt u (KSCrop.plain M e))
  rintro rfl
  obtain ⟨x,n⟩ := exists_ne (0:M)
  exact visible u (x:=x) (fun h => (h rfl).elim) (fun _ => rfl)
    (by rintro ⟨_,e⟩;exact n e.symm)

end
end KSLocus