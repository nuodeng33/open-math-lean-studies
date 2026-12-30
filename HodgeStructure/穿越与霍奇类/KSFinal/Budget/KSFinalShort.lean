import KSFinalCommon

namespace KSFinal
noncomputable section
namespace Budget
open KSFull KSFinal.Actual KSFinal.Quartic Filter Topology

variable {d : ℚ}


def short : Set (Fin 8) := {i | i < 6}

instance shortDec (i : Fin 8) : Decidable (i∈short) := inferInstanceAs (Decidable (i<6))

theorem short_star (d : ℚ) (R : Submodule ℚ QMat) (hr : closed R)
    (hp : P d∈R) (hx : ∀ i, i≠2 → leftAxis d i ∈R ∧ rightAxis d i∈R)
    (i : Fin 8) (hm : i∈short) (hi : i ≠ 2) : eV d i * eV d 2 ∈R := by
  rcases test_index i with rfl|rfl|⟨j,rfl⟩|⟨j,rfl⟩
  · exact hp
  · exact False.elim (hi rfl)
  · exact (hx j (by rintro rfl; exact (by decide : negFirst 2 ∉ short) hm)).1
  · have ht := hr _ (hx j (by rintro rfl; exact (by decide : negLast 2 ∉ short) hm)).2 _ hp
    have h1 : eV d 1 * eV d 1 = 1 := by
      rw [eV_square,(sample_weights d 0).1,one_smul]
    obtain ⟨_,hh,_,hh',_⟩ := sample_orthogonal j
    rw [br,rightAxis,posA,Quartic.P,posA,posB,V,
      TwoPairs.common_left _ _ _ h1 (eV_anti _ _ _ hh),
      TwoPairs.common_left _ _ _ h1 (eV_anti d 1 2 (by decide)),
      eV_anti d _ _ hh',neg_neg] at ht
    apply undo_scale R _ _ (by norm_num : (-2:ℚ)≠0)
    convert ht using 1
    module

theorem short_all (d : ℚ) (R : Submodule ℚ QMat) (hr : closed R)
    (h : ∀ i : Fin 8, i∈short → i ≠ 2 → eV d i * eV d 2 ∈ R)
    (i j : Fin 8) (hm : i∈short) (hn : j∈short) (hne : i ≠ j) : eV d i * eV d j ∈ R := by
  by_cases hi : i=2
  · subst i
    rw [eV_anti d _ _ hne]
    exact R.neg_mem (h j hn hne.symm)
  by_cases hj : j=2
  · subst j
    exact h i hm hi
  have ht := hr _ (h i hm hi) _ (h j hn hj)
  have h1 : eV d 2 * eV d 2 = 1 := by
    rw [eV_square,(sample_weights d 0).2.1,one_smul]
  rw [br,TwoPairs.common_right _ _ _ h1 (eV_anti d _ _ (Ne.symm hj)),
    TwoPairs.common_right _ _ _ h1 (eV_anti d _ _ (Ne.symm hi)),
    eV_anti d _ _ hne.symm,neg_neg] at ht
  apply undo_scale R _ _ (by norm_num : (-2:ℚ)≠0)
  convert ht using 1
  module

theorem six_layers (hd : 0<d) (R : ℚ → Submodule ℚ QMat)
    (hr : ∀ t, closed (R t)) (hb : ∀ t, R t ≤ rotationsOn d short)
    (hp : P d∈attainable R)
    (h : ∀ i, i≠2 → jet R (leftAxis d i) (rightAxis d i)) :
    ∀ᶠ t in 𝓝 (0:ℚ), t ≠ 0 → R t = rotationsOn d short := by
  apply eventual_span _ R hb
  apply Submodule.span_le.mpr
  rintro _ ⟨i,j,hi,hj,hij,rfl⟩
  have hc := attainable_closed R hr
  apply short_all d _ hc _ i j hi hj hij
  apply short_star d _ hc hp
  intro k hk
  refine ⟨(h k hk).position,?_⟩
  have hh : ∃ j : Fin 3, j ≠ k ∧ j ≠ 2 := by
    by_cases he : k=0
    · exact ⟨1,by omega,by decide⟩
    exact ⟨0,Ne.symm he,by decide⟩
  obtain ⟨l,hl,hn⟩ := hh
  exact recover_pair hd hr k l hl (h k hk) (h l hn)

end Budget
end
end KSFinal
