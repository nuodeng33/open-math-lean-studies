module

public import RankCompetition.NR01.TransferPentagon

/-! Count the incidences forced by the local two-ray obstruction.
A marked vertex must either lie on a long face or be next to an
unmarked vertex. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Transfer
open RankCompetition.NR01.Odd Odd.Slice

variable {n r : ℕ} [NeZero n] {p : Pair n r}

def bigCorners (p : Pair n r) := univ.filter fun x => LongFace p x

lemma unitStar_or_neighbor (p : Pair n r) (x : LiftVertices p) {M : Finset (LiftVertices p)}
    (hx : x ∈ M) (hm : ∀ y ∈ M, deficit p y = 0) :
    UnitStar p x ∨ ∃ y ∈ Mᶜ, Linked x y := by
  by_cases he : UnitStar p x
  · exact Or.inl he
  right
  unfold UnitStar at he
  push Not at he
  obtain ⟨y,hy,hy'⟩ := he
  have hne : ¬ act p x ⊆ act p y := by
    intro hs
    have hh : x = y := Subtype.ext (x.property.unique y.property.1.1 hs)
    exact hy' (hh ▸ hm x hx)
  obtain ⟨i,hi,hj⟩ := not_subset.mp hne
  refine ⟨y,mem_compl.mpr (fun h => hy' (hm y h)),i,hi,hj,?_⟩
  intro k hk hki
  by_contra h
  exact hki (card_le_one.mp hy k (mem_sdiff.mpr ⟨hk,h⟩) i (mem_sdiff.mpr ⟨hi,hj⟩))

theorem SimpleLift.long_count (hs : SimpleLift p) (hn : 3 ≤ n) (hr : r < prediction n) :
    n ≤ (bigCorners p).card +
      (Fintype.card (LiftVertices p) - n) * finrank ℝ p.dir := by
  obtain ⟨e,he⟩ := p.representatives hn
  let M := univ.image e
  have hm : M.card = n := by rw [card_image_of_injective _ e.injective,card_univ,Fintype.card_fin]
  have hz (y) (hy : y ∈ M) : deficit p y = 0 := by
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    exact deficit_zero (he j)
  have hu : M ⊆ bigCorners p ∪ (Mᶜ.biUnion neighbors) := by
    intro x hx
    rcases unitStar_or_neighbor p x hx hz with h|⟨y,hy,h⟩
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hs.long hn hr h⟩)
    exact mem_union_right _ (mem_biUnion.mpr
      ⟨y,hy,mem_neighbors.mpr (h.reverse ((hs x).card.trans (hs y).card.symm))⟩)
  have hw : (Mᶜ.biUnion neighbors).card ≤ (Fintype.card (LiftVertices p)-n)*finrank ℝ p.dir := by
    have ht : ∀ y ∈ Mᶜ, (neighbors y).card ≤ finrank ℝ p.dir :=
      fun y _ => (neighbors_card hs (p.no_ray hn) y).le
    have h := card_biUnion_le.trans (sum_le_sum ht)
    rw [sum_const,smul_eq_mul,card_compl,hm] at h
    exact h
  exact hm.ge.trans ((card_le_card hu).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left hw _)))

theorem SimpleLift.lower_count (hs : SimpleLift p) (hn : 3 ≤ n)
    (hc : (bigCorners p).card + (Fintype.card (LiftVertices p) - n) * finrank ℝ p.dir < n) :
    prediction n ≤ r := by
  by_contra! hr
  exact hc.not_ge (hs.long_count hn hr)

end RankCompetition.NR01.Transfer
