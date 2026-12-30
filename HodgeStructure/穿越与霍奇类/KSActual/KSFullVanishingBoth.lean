import KSFullVanishingKnown

namespace KSVanishing
open CategoryTheory CategoryTheory.Limits HomologicalComplex KSSite
open scoped Matrix Manifold ContDiff
noncomputable section

open KSNetwork (directRegular oppositeRegular)
variable (L : KSSeed.LatticeMap)

theorem forward : five (directRegular L) := by
  obtain ⟨a,b,c,d,e⟩ := KSReduced.first L
  exact ⟨known _ _ _ a 2 (fun _ t _ => KSCrop.sumBoth KSLocale.fixed (.inl t)),
    fun i => known _ _ _ (b i) 1 (fun _ t _ => KSCrop.sumFirst KSLocale.fixed i (.inl t)),
    fun j => known _ _ _ (c j) 0 (fun _ t _ => KSCrop.plain _ t),
    fun j => known _ _ _ (d j) 1 (fun _ t _ => KSCrop.productFirst (KSLocale.across 4 5) j (.inl t)),
    known _ _ _ e 2 (fun _ t _ => KSCrop.productBoth (KSLocale.across 4 5) (.inl t))⟩

theorem backward : five (oppositeRegular L) := by
  obtain ⟨a,b,c,d,e⟩ := KSReduced.second L
  exact ⟨known _ _ _ a 2 (fun _ t _ => KSCrop.sumBoth KSLocale.fixed (.inl t)),
    fun i => known _ _ _ (b i) 1 (fun _ t _ => KSCrop.sumFirst KSLocale.fixed i (.inl t)),
    fun j => known _ _ _ (c j) 0 (fun _ t _ => KSCrop.plain _ t),
    fun j => known _ _ _ (d j) 1 (fun _ t _ => KSCrop.productFirst (KSLocale.across 5 4) j (.inl t)),
    known _ _ _ e 2 (fun _ t _ => KSCrop.productBoth (KSLocale.across 5 4) (.inl t))⟩

theorem all :
    (∀ l : KSSeed.LatticeMap, five (directRegular l) ∧ five (oppositeRegular l)) ∧
    (∃ D : KSReceipt.Tables, KSOutcome.actual D) ∧
    (∀ D : KSReceipt.Tables, KSOutcome.actual D) :=
  ⟨fun l => ⟨forward l,backward l⟩,KSOutcome.all⟩

end
end KSVanishing