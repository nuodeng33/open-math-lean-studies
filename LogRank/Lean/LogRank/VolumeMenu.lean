module

public import LogRank.VolumeClose
public import LogRank.VolumeTough

/-! A menu chosen from all real subspaces can be treated even when its infimum is not attained. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Volume

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real


open RealMenu StructureCompetition
variable [Fintype X] [Fintype Y] {g : X → Y → Bool} {L δ : ℝ} {j : ℕ}

theorem many_near (hj : 0 < j) (he : freeMenuError g k j < δ) :
    ∃ i : FreeIndex Y k, Fintype.card X ≤ j*(nearRows g i δ).card := by
  obtain ⟨_,⟨T,hT,hc,rfl⟩,hlt⟩ :=
    exists_lt_of_csInf_lt (W_set_nonempty (freeStrategy Y k) (targets g) hj) he
  let _ := hT.to_subtype
  have hs (x : X) : ∃ i : ↥T, x ∈ nearRows g i.val δ := by
    obtain ⟨i,hi,hh⟩ := Finset.exists_mem_eq_inf' hT
      (fun i => strategyErr (freeStrategy Y k) i ((bitMatrix g).row x))
    exact ⟨⟨i,hi⟩,(mem_nearRows g i δ x).mpr (hh.symm.trans_lt
      ((menuPointErr_le_menuErr _ (targets_compact g) T hT (row_target g x)).trans_lt hlt))⟩
  choose a ha using hs
  obtain ⟨i,hi⟩ := Sparse.large_class univ a
  rw [card_univ,Fintype.card_coe] at hi
  refine ⟨i,hi.trans (Nat.mul_le_mul hc (card_le_card ?_))⟩
  intro x hx
  rw [← (mem_filter.mp hx).2]
  exact ha _

theorem Tough.menu (h : Tough g q L) (hr : (commMatrix g).rank ≤ r)
    (hj : 0 < j) (hq : j ≤ 2^q) (he : price r k δ ≤ L) :
    δ ≤ freeMenuError g k j := by
  by_contra! hh
  have hd := (freeMenu_nonneg g k hj).trans hh.le
  obtain ⟨i,hi⟩ := many_near hj hh
  let A := nearRows g i δ
  have hm : Fintype.card X ≤ 2^q * Fintype.card ↥A := by
    rw [Fintype.card_coe]
    exact hi.trans (Nat.mul_le_mul_right _ hq)
  have hl := h (Function.Embedding.subtype (fun x => x ∈ A))
    (Function.Embedding.refl Y) hm (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))
  apply hl.not_ge
  exact (close_rows hr i hd (Subset.rfl : A ⊆ nearRows g i δ)).trans
    (mul_le_mul_of_nonneg_left he (by unfold areaRoot; positivity))

end LogRank.Volume
