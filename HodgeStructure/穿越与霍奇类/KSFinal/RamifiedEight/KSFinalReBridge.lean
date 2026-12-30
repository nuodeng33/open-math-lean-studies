import KSFinalRePack

namespace KSFinal
noncomputable section
namespace RamifiedEight
open SpectralMenu StructureCompetition SupportChoice RamifiedJet
open scoped Classical

variable {K : Type} [Field K] {E H c j e i : ℕ}

theorem slots_fit (h : Slots E H j c) :
    Fits E H (fun _ : Fin j => c) := by
  obtain ⟨f,hf,ha⟩ := h
  let g := fun i => (f i,c)
  refine fits_of_menu (f:=g) ?_ (fun _ => le_rfl) ?_ ?_
  · rintro e q ⟨i,hg⟩
    have he : f i = e := congrArg Prod.fst hg
    have hq : c = q := congrArg Prod.snd hg
    subst e q
    exact (hf i).1
  · intro a hp he
    obtain ⟨i,hi⟩ := ha a hp he
    exact ⟨f i,c,⟨i,rfl⟩,hi⟩
  · rintro e q ⟨i,hg⟩
    have he : f i = e := congrArg Prod.fst hg
    have hq : c = q := congrArg Prod.snd hg
    subst e q
    exact (hf i).2

theorem fit_slots (h : Fits E H (fun _ : Fin j => c)) : Slots E H j c := by
  obtain ⟨g,hp,hc,ht,hs⟩ := menu_of_fits h
  refine ⟨fun i => (g i).1,fun i => ⟨hp _ _ ⟨i,rfl⟩,
    (hs _ _ ⟨i,rfl⟩).trans (hc i)⟩,?_⟩
  intro a ha he
  obtain ⟨e,q,⟨i,hi⟩,hh⟩ := ht _ ha he
  have hen : (g i).1 = e := congrArg Prod.fst hi
  exact ⟨i, by change a ∣ (g i).1; rw [hen]; exact hh⟩

theorem coverage (K : Type) [Field K] (hE : 0 < E) (hH : 0 < H) (hj : 0 < j) :
    Covers (ok K E H c) j ↔ Fits E H (fun _ : Fin j => c) :=
  (cover_iff K hE hH hj).trans ⟨slots_fit,fit_slots⟩

theorem all_inputs (K : Type) [Field K] (hE : 0 < E) (hH : 0 < H) (hj : 0 < j) :
    Covers (ok K E H c) j ↔ Works K E H (fun _ : Fin j => c) :=
  (coverage K hE hH hj).trans (exact_caps K _ E hH).symm

/-- On the incidence of allowed complex responses, both minima over
continuous surjections are computed from the integer divisibility test. -/
theorem intrinsic (K : Type) [Field K] (hE : 0 < E) (hH : 0 < H) (hj : 0 < j) (c : ℕ) :
    Intrinsic (ok K E H c) j (if Fits E H (fun _ : Fin j => c) then 0 else 1) ∧
    Nonempty (ConnectedComponents (robustLocus (out (axes (ok K E H c))))) ∧
    Nonempty (ConnectedComponents (stableCore (out (axes (ok K E H c))))) :=
  ⟨intrinsic_of_iff _ hE hj (closed K E H c) (coverage K hE hH hj),axes_components _⟩

end RamifiedEight
end
end KSFinal
