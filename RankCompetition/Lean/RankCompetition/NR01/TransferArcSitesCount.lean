module

public import RankCompetition.NR01.TransferArcEdges
public import RankCompetition.NR01.TransferDiagonalBound

/-! The two sites bearing index i cannot both participate
in one term. Count saturated cells by the indices used in
the corresponding support rectangles. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.NR01.Transfer.Arc
open Diagonals

variable {n r : ℕ} {u v : Fin n → ℝ}

def used (u v : Fin n → ℝ) (i : Fin n) := u i ≠ 0 ∨ v i ≠ 0

lemma index_count (hz : ∀ i, u i*v i = 0) :
    (sites (tight u v)).card ≤ (univ.filter (used u v)).card := by
  let f (i : Fin n) := if u i = 0 then 2*i.val else 2*i.val+1
  apply le_trans _ (card_image_le (f := f))
  apply card_le_card
  intro a ha
  obtain ⟨p,hp,ha⟩ := mem_biUnion.mp ha
  obtain ⟨hp,he⟩ := (mem_filter.mp hp).2
  obtain ⟨hu,hv⟩ := mul_ne_zero_iff.mp (fun h => hp.ne' (he.symm.trans h) : u p.1*v p.2 ≠ 0)
  rcases mem_insert.mp ha with h|h
  · exact mem_image.mpr ⟨p.1,mem_filter.mpr ⟨mem_univ _,Or.inl hu⟩,by simp [f,hu,h]⟩
  have he' := (mul_eq_zero.mp (hz p.2)).resolve_right hv
  exact mem_image.mpr ⟨p.2,mem_filter.mpr ⟨mem_univ _,Or.inr hv⟩,
    by simp [f,he',mem_singleton.mp h]⟩

variable {U : Fin n → Fin r → ℝ} {V : Fin r → Fin n → ℝ}

def support (U : Fin n → Fin r → ℝ) (V : Fin r → Fin n → ℝ) (i : Fin n) :=
  univ.filter fun k => used (fun j => U j k) (V k) i

lemma contribution (hu : ∀ i k, 0 ≤ U i k) (hv : ∀ k j, 0 ≤ V k j)
    (he : ∀ i j, slack n i j = ∑ k, U i k * V k j) (k i j) :
    U i k * V k j ≤ slack n i j := by
  rw [he]
  exact single_le_sum (s := univ) (f := fun l => U i l*V l j)
    (fun _ _ => mul_nonneg (hu _ _) (hv _ _)) (mem_univ _)

theorem support_bound (ho : Odd n) (hn : 3 ≤ n)
    (hu : ∀ i k, 0 ≤ U i k) (hv : ∀ k j, 0 ≤ V k j)
    (he : ∀ i j, slack n i j = ∑ k, U i k * V k j) :
    (singles U V).card ≤ ∑ i, (support U V i).card := by
  have h (k) : (tight (fun i => U i k) (V k)).card ≤
      (univ.filter (used (fun i => U i k) (V k))).card := by
    apply (edge_bound ho hn (fun _ => hu _ k) (hv k) (contribution hu hv he k)
      (Subset.refl _)).trans
    apply index_count
    intro i
    exact le_antisymm ((contribution hu hv he k i i).trans_eq
      ((zero_iff hn i i).mpr (Or.inl rfl))) (mul_nonneg (hu _ _) (hv _ _))
  apply (((card_le_card (covered hu hv he)).trans card_biUnion_le).trans
    (sum_le_sum fun k _ => h k)).trans_eq
  simp only [support,card_filter]
  exact sum_comm

end RankCompetition.NR01.Transfer.Arc
