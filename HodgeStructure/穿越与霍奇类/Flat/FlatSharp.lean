import FlatFamily
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.EquivFin

open Finset SpectralMenu PowerSeries StructureCompetition SupportChoice
open scoped Classical PowerSeries.WithPiTopology
noncomputable section

namespace FlatMotion

variable {M N k j : ℕ}

theorem separated (F : Fin M → Finset (Fin N)) (b : ℕ) (hM : 0 < M)
    (hF : ∀ i j, F i ⊆ F j → i = j) (j : ℕ) :
    Covers (meets F b F) j ↔ M ≤ j := by
  rw [menu F b F hM]
  constructor
  · rintro ⟨T,_,hc,h⟩
    have hu : univ ⊆ T := by
      intro i _
      obtain ⟨r,hr,hi⟩ := h i
      exact (hF i r hi).symm ▸ hr
    simpa using (card_le_card hu).trans hc
  · intro hj
    exact ⟨univ, ⟨⟨0,hM⟩,mem_univ _⟩, by simpa, fun i => ⟨i,mem_univ _,Subset.rfl⟩⟩

/-- Label all k-subsets by distinct ray indices. -/
def label (N k : ℕ) : Fin (N.choose k) ≃ ↥(powersetCard k (univ : Finset (Fin N))) :=
  (Fintype.equivFinOfCardEq (by simp)).symm

def layer (N k : ℕ) (i : Fin (N.choose k)) : Finset (Fin N) := (label N k i).val

theorem size (i : Fin (N.choose k)) : (layer N k i).card = k :=
  (mem_powersetCard.mp (label N k i).property).2

theorem incomparable (i j : Fin (N.choose k)) (h : layer N k i ⊆ layer N k j) : i = j := by
  apply (label N k).injective
  exact Subtype.ext (eq_of_subset_of_card_le h ((size j).le.trans (size i).ge))

theorem can_extend (hk : k ≤ N) (I : Finset (Fin N)) :
    (∃ j, I ⊆ layer N k j) ↔ I.card ≤ k := by
  constructor
  · rintro ⟨j,hj⟩
    exact (card_le_card hj).trans (size j).le
  · intro h
    obtain ⟨J,hJ,hU,hk'⟩ := exists_subsuperset_card_eq (subset_univ I) h (by simpa)
    obtain ⟨j,hj⟩ := (label N k).surjective ⟨J,mem_powersetCard.mpr ⟨hU,hk'⟩⟩
    exact ⟨j,by unfold layer; rw [hj]; exact hJ⟩

/-- Works for every jet bound, every test set and every menu size.
Both notions of presentation lower bound are computed from the raw products. -/
theorem all_layers (hk : 0 < k) (h : k ≤ N) (b : ℕ) :
    (∀ i : Fin N, ∀ p : Germ, ∀ m ≤ b, coeff m (test (layer N k) b p i) = 0) ∧
    (∀ I : Finset (Fin N),
      (∃ p : Germ, ∀ i ∈ I, test (layer N k) b p i = 0) ↔ I.card ≤ k) ∧
    (∀ j : ℕ, 0 < j →
     Intrinsic (meets (layer N k) b (layer N k)) j (if N.choose k ≤ j then 0 else 1)) ∧
    Nonempty (ConnectedComponents (robustLocus
      (out (axes (meets (layer N k) b (layer N k)))))) ∧
    Nonempty (ConnectedComponents (stableCore
      (out (axes (meets (layer N k) b (layer N k)))))) := by
  have hm := Nat.choose_pos h
  refine ⟨?_,?_,?_,axes_components _⟩
  · intro i
    obtain ⟨j,hj⟩ := (can_extend h {i}).mpr (by simpa)
    exact silent _ _ _ ⟨j,hj (mem_singleton_self _)⟩
  · intro I
    exact (possible _ _ hm I).trans (can_extend h I)
  · intro j hj
    exact intrinsic_of_iff _ hm hj (requests_closed _ _ _)
      (separated _ b hm incomparable j)

end FlatMotion
end