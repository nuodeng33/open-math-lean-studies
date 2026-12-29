module

public import LogRank.EvasiveExtend

/-! Complete a dispersed list to full ambient rank, using only original labels. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Evasive

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}

variable {M : Matrix X Y ℝ} {a : Fin m → X} {g : ℕ}

open Sparse
variable [Fintype X] [Fintype Y]

theorem Spread.fill (hs : Spread M r g a) (hm : M.rank ≤ m) :
    ∃ b : Fin m → X, Spread M r g b ∧ (M.submatrix b id).rank = M.rank := by
  let S := univ.filter fun b : Fin m → X => Spread M r g b
  have hp : S.Nonempty := ⟨a,mem_filter.mpr ⟨mem_univ _,hs⟩⟩
  obtain ⟨b,hb,h⟩ := S.exists_max_image (fun b => (M.submatrix b id).rank) hp
  have hh := (mem_filter.mp hb).2
  refine ⟨b,hh,le_antisymm (M.rank_submatrix_le _ _) (le_of_not_gt fun ht => ?_)⟩
  obtain ⟨c,hc,he⟩ := hh.gain hm ht
  exact he.not_ge (h c (mem_filter.mpr ⟨mem_univ _,hc⟩))

variable {f : X → Y → Bool}

theorem list_of_failure (hr : (commMatrix f).rank = r) (hm : r ≤ 2^n) (hg : 0 < g)
    (h : ¬ Extracts (Thin f (retain g r)) (2^fee g n)) :
    ∃ a : Fin (2^n) → X, Spread (commMatrix f) r g a ∧
      ((commMatrix f).submatrix a id).rank = r := by
  suffices hs : ∃ a : Fin (2^n) → X, Spread (commMatrix f) r g a by
    obtain ⟨a,ha⟩ := hs
    obtain ⟨b,hb,he⟩ := ha.fill (hr.le.trans hm)
    exact ⟨b,hb,he.trans hr⟩
  by_contra hn
  apply h
  intro S
  by_cases hs : S.Nonempty
  · let _ := hs.to_subtype
    let N := (commMatrix f).submatrix (Subtype.val : S → X) id
    have ht : ¬ ∃ l : Fin (2^n) → ↥S, Spread N r g l := by
      rintro ⟨l,hl⟩
      exact hn ⟨fun i => (l i).val,hl⟩
    obtain ⟨A,ha,hA⟩ := dense_strip hm hg ht
    refine ⟨ambient A,Sparse.ambient_subset A,?_,?_⟩
    · rw [stable_ambient_card]
      simpa only [Fintype.card_coe] using ha
    let u (x : ↥(ambient A)) : ↥A :=
      ⟨(mem_ambient.mp x.property).choose,(mem_ambient.mp x.property).choose_spec.1⟩
    have hv (x : ↥(ambient A)) : (u x).val.val = x.val :=
      (mem_ambient.mp x.property).choose_spec.2
    have hj := (N.submatrix (Subtype.val : A → ↥S) id).rank_submatrix_le u id
    have he : (N.submatrix (Subtype.val : A → ↥S) id).submatrix u id =
        bitMatrix (strip f (ambient A)) := by
      ext x y
      change (commMatrix f) (u x).val.val y = (commMatrix f) x.val y
      rw [hv]
    rw [he] at hj
    exact hj.trans hA
  rw [not_nonempty_iff_eq_empty.mp hs]
  exact ⟨∅,Subset.rfl,by simp,(rank_le_card_height _).trans (by simp)⟩

end LogRank.Evasive
