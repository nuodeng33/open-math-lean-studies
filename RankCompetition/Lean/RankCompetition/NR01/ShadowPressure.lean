module

public import RankCompetition.NR01.ShadowWindow

/-!
# A quantitative lower bound on invisible neighbors
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Cubic

open Gon

variable {n : ℕ}

open Slice

namespace Restricted

variable {r d : ℕ} [NeZero n] (F : Restricted n r d) {i j a b x y : Fin n} {s t : Fin r}

theorem edge_set (x : Fin n) :
    ∃ U : Finset (Fin r), U.card = d+1 ∧ x ∈ F.block U ∧ x+1 ∈ F.block U := by
  have h1 : ¬F.A (x+1) ⊆ F.A x := by
    intro h
    exact (cyclic_step F.size x).1.symm (F.A_inj
      (eq_of_subset_of_card_le h (by rw [F.cols.1,F.cols.1])))
  obtain ⟨p,hp,hn⟩ := not_subset.mp h1
  have he : insert p (F.B x) = F.A (x+1) := by
    apply eq_of_subset_of_card_le (insert_subset hp (F.B_right x))
    rw [card_insert_of_notMem (fun e => hn (F.B_left x e)),F.B_size,F.cols.1]
  refine ⟨insert p (F.A x),by rw [card_insert_of_notMem hn,F.cols.1],
    F.mem_block.mpr (subset_insert _ _),F.mem_block.mpr ?_⟩
  rw [← he]
  exact insert_subset_insert _ (F.B_left x)


open Fin.CommRing

def blocked := F.Y ∪ F.X.image (fun x => x-1-1)

theorem dirty (hn : 35 ≤ n) (hs : 2*(d+1) < n) (hw : F.Wide) (hd : 2 ≤ d)
    (e : Fin n) :
    ∃ a ∈ F.blocked, 0 < (e-a).val ∧ (e-a).val ≤ d := by
  by_cases hx : e ∈ F.X
  · refine ⟨e-1-1,mem_union_right _ (mem_image.mpr ⟨e,hx,rfl⟩),?_⟩
    have h := (dist_step F.size (e-1-1)).2
    rw [sub_add_cancel,sub_add_cancel] at h
    omega
  by_cases hy : e+1 ∈ F.X
  · refine ⟨e-1,mem_union_right _ (mem_image.mpr ⟨e+1,hy,by rw [add_sub_cancel_right]⟩),?_⟩
    have h := (dist_step F.size (e-1)).1
    rw [sub_add_cancel] at h
    omega
  obtain ⟨U,hu,h1,h2⟩ := F.edge_set e
  have h : F.Clean U e := ⟨hu,h1,h2,hx,hy⟩
  obtain ⟨a,b,hr⟩ := stretch_exists F.size
    (lt_of_le_of_lt (F.card_block hu) (by omega)) h1 h2
  have h3 := (short_run hr).trans (F.card_block hu)
  obtain ⟨hp,hp'⟩ := F.inside h hr h1
  obtain ⟨_,hq⟩ := F.inside h hr h2
  rw [show e+1-a = e-a+1 by abel,Fin.val_add,Fin.val_one',
    Nat.mod_eq_of_lt (show 1 < n by omega),Nat.mod_eq_of_lt (by omega)] at hq
  refine ⟨a,?_,hp,by omega⟩
  by_contra nh
  apply F.no_window hn hs hw h hr (fun e => nh (mem_union_left _ e))
  intro he
  exact nh (mem_union_right _ (mem_image.mpr ⟨a+1+1,he,by simp⟩))

/-- If every perimeter mass row has at least four positive labels then
every length-`d` interval meets an exceptional star on one of the two sides. -/
theorem hidden_bound (hn : 35 ≤ n) (hs : 2*(d+1) < n) (hw : F.Wide) (hd : 2 ≤ d) :
    n ≤ d * (F.X.card + F.Y.card) := by
  let L := fun i : ℕ => F.blocked.image fun a => a + ((i+1:ℕ) : Fin n)
  have hsub : (univ : Finset (Fin n)) ⊆ (range d).biUnion L := by
    intro e _
    obtain ⟨a,ha,h1,h2⟩ := F.dirty hn hs hw hd e
    refine mem_biUnion.mpr ⟨(e-a).val-1,mem_range.mpr (by omega),mem_image.mpr ⟨a,ha,?_⟩⟩
    rw [Nat.sub_add_cancel h1]
    have he : ((e-a).val : Fin n) = e-a := by
      apply Fin.ext
      rw [Fin.val_natCast,Nat.mod_eq_of_lt (e-a).isLt]
    rw [he,add_sub_cancel]
  have hb : F.blocked.card ≤ F.X.card + F.Y.card := by
    rw [add_comm]
    exact (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
  have hc (i : ℕ) (_ : i ∈ range d) : (L i).card ≤ F.X.card + F.Y.card :=
    card_image_le.trans hb
  have h := ((card_le_card hsub).trans card_biUnion_le).trans (sum_le_sum hc)
  rw [card_univ,Fintype.card_fin,sum_const,card_range,smul_eq_mul] at h
  exact h

end Restricted

end RankCompetition.NR01.Odd.Cubic
