module

public import RankCompetition.NR01.TransferArcCore

/-! Orient every saturated edge along its shorter arc. In the
absence of leaves two different edges cannot start at the same
site. Deleting leaves then gives the inequality for every
subfamily of saturated cells, at odd order. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.NR01.Transfer.Arc
open Diagonals

variable {n : ℕ} {T : Finset (Cell n)} {u v : Fin n → ℝ}

def origin (p : Cell n) := start n (lowerSite p) (upperSite p)

lemma origin_end (p : Cell n) : origin p ∈ ends p := by
  have hp : origin p = lowerSite p ∨ origin p = upperSite p := by
    by_cases h : upperSite p - lowerSite p ≤ n
    · exact .inl (by simp [origin,start,h])
    exact .inr (by simp [origin,start,h])
  rcases hp with h|h <;> rw [h] <;> simp only [lowerSite,upperSite,ends,mem_insert,mem_singleton] <;> omega

lemma origin_size (p : Cell n) :
    origin p < 2*n ∧ first (origin p) p = 0 ∧ last (origin p) p ≤ n :=
  shift_from (bounds p).1 (bounds p).2

lemma Core.unique (h : Core T) (ho : Odd n) (hn : 3 ≤ n)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ j, 0 ≤ v j) (hs : ∀ i j, u i*v j ≤ slack n i j)
    (hT : T ⊆ tight u v) : Set.InjOn (@origin n) (↑T : Set (Cell n)) := by
  intro p hp q hq he
  have h₁ := origin_size p
  have h₂ := origin_size q
  rw [← he] at h₂
  obtain ⟨w,hm⟩ := arrows_band ho hn h₁.1 hT
  have hc := h.ordered h₁.1 hn hu hv hs hT
  have ha : arrows T (origin p) 0 (last (origin p) p) := ⟨p,hp,h₁.2.1,rfl⟩
  have hb : arrows T (origin p) 0 (last (origin p) q) := ⟨q,hq,h₂.2.1,rfl⟩
  refine unique_ends h₁.1 (h₁.2.1.trans h₂.2.1.symm) (le_antisymm ?_ ?_)
  · exact le_of_not_gt fun hlt => hm.empty_arc ho hc ha (by omega)
      ⟨_,⟨0,Or.inr hb⟩,hc.incr _ _ hb,hlt⟩
  exact le_of_not_gt fun hlt => hm.empty_arc ho hc hb (by omega)
    ⟨_,⟨0,Or.inr ha⟩,hc.incr _ _ ha,hlt⟩

lemma Core.bound (h : Core T) (ho : Odd n) (hn : 3 ≤ n)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ j, 0 ≤ v j) (hs : ∀ i j, u i*v j ≤ slack n i j)
    (hT : T ⊆ tight u v) : T.card ≤ (sites T).card := by
  rw [← card_image_of_injOn (h.unique ho hn hu hv hs hT)]
  apply card_le_card
  intro x hx
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
  exact mem_biUnion.mpr ⟨p,hp,origin_end p⟩

lemma shrink {p : Cell n} {a : ℕ} (hp : p ∈ T) (ha : a ∈ ends p)
    (hf : ∀ q ∈ T, q ≠ p → a ∉ ends q) : sites (T.erase p) ⊂ sites T := by
  have hsub : sites (T.erase p) ⊆ sites T := by
    intro b hb
    obtain ⟨q,hq,hb⟩ := mem_biUnion.mp hb
    exact mem_biUnion.mpr ⟨q,(mem_erase.mp hq).2,hb⟩
  apply (ssubset_iff_of_subset hsub).mpr
  refine ⟨a,mem_biUnion.mpr ⟨p,hp,ha⟩,?_⟩
  intro he
  obtain ⟨q,hq,hqa⟩ := mem_biUnion.mp he
  exact hf _ (mem_erase.mp hq).2 (mem_erase.mp hq).1 hqa

theorem edge_bound (ho : Odd n) (hn : 3 ≤ n)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ j, 0 ≤ v j) (hs : ∀ i j, u i*v j ≤ slack n i j)
    (hT : T ⊆ tight u v) : T.card ≤ (sites T).card := by
  induction T using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hc : Core S
    · exact hc.bound ho hn hu hv hs hT
    unfold Core at hc
    push Not at hc
    obtain ⟨p,hp,a,ha,hf⟩ := hc
    have hh := ih _ (erase_ssubset hp) ((erase_subset _ _).trans hT)
    have ht := card_lt_card (shrink hp ha hf)
    rw [card_erase_of_mem hp] at hh
    omega

end RankCompetition.NR01.Transfer.Arc
