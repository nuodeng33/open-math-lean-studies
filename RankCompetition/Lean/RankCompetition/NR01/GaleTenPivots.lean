module

public import RankCompetition.NR01.GaleTenScene

/-!
# Incident edges and their old representatives
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Ten

open Slice Gon

namespace Scene

variable {n : ℕ} [NeZero n] (C : Scene n) {x y : C.Pt} {i j k : Label}

theorem exists_star (x : C.Pt) : Nonempty (Star x) := by
  obtain ⟨D,hd⟩ := C.generic.directions
  have he (i : Label) : ∃ (y : C.Pt) (j : Label), i ∈ active x.val →
      j ∉ active x.val ∧ i ∉ active y.val ∧
      (∀ k ∈ active x.val, k ≠ i → k ∈ active y.val) ∧ j ∈ active y.val := by
    by_cases hi : i ∈ active x.val
    · obtain ⟨y,_,_,_,hy,hk,j,hj,hjx⟩ := hd.pivot C.no_ray x hi
      exact ⟨y,j,fun _ => ⟨hjx,hy,hk,hj⟩⟩
    exact ⟨x,i,fun h => (hi h).elim⟩
  choose p a hp using he
  exact ⟨⟨p,a,fun i h => (hp i h).1,fun i h => (hp i h).2.1,
    fun i h => (hp i h).2.2.1,fun i h => (hp i h).2.2.2⟩⟩

def star (x : C.Pt) : Star x := Classical.choice (C.exists_star x)
def pivot (x : C.Pt) (i : Label) := (C.star x).next i
def add (x : C.Pt) (i : Label) := (C.star x).entered i

theorem keep (hi : i ∈ active x.val) (hj : j ∈ active x.val) (hne : j ≠ i) :
    j ∈ active (C.pivot x i).val :=
  (C.star x).kept i hi j hj hne

theorem omit_label (hi : i ∈ active x.val) : i ∉ active (C.pivot x i).val :=
  (C.star x).omits i hi

theorem edge (hi : i ∈ active x.val) : Linked x (C.pivot x i) :=
  ⟨i,hi,C.omit_label hi,fun _ => C.keep hi⟩

theorem exchange (hi : i ∈ active x.val) :
    active (C.pivot x i).val = (insert (C.add x i) (active x.val)).erase i := by
  symm
  apply eq_of_subset_of_card_le
  · intro j hj
    obtain ⟨hne,hm⟩ := mem_erase.mp hj
    rcases mem_insert.mp hm with rfl|h
    · exact (C.star x).adds i hi
    exact C.keep hi h hne
  have h := card_erase_add_one (mem_insert_of_mem (b:=C.add x i) hi)
  have hf : C.add x i ∉ active x.val := (C.star x).enters i hi
  rw [card_insert_of_notMem hf,C.five] at h
  rw [C.five]
  omega

theorem pivot_unique (hi : i ∈ active x.val) (hy : i ∉ active y.val)
    (h : ∀ j ∈ active x.val, j ≠ i → j ∈ active y.val) : y = C.pivot x i :=
  same_ray hi hy (C.omit_label hi) h (fun _ => C.keep hi)

theorem pivot_inj (hi : i ∈ active x.val) (hj : j ∈ active x.val)
    (he : C.pivot x i = C.pivot x j) : i = j := by
  by_contra hn
  apply C.omit_label hi
  rw [he]
  exact C.keep hj hi hn

theorem old_zero (hi : i ∈ active x.val) : C.old x i = 0 := mem_active.mp (C.retain x hi)

theorem old_nn (x : C.Pt) (k : Label) : 0 ≤ C.old x k := (C.feasible x).2 k

theorem old_pivot_pos (hi : i ∈ active x.val) (h : C.old (C.pivot x i) ≠ C.old x) :
    0 < C.old (C.pivot x i) i := by
  refine (C.old_nn _ _).lt_of_ne fun e => h ?_
  apply x.property.2.unique (C.feasible _).1 (C.feasible _).1
  intro j hj
  rw [C.old_zero hj]
  by_cases he : j = i
  · subst j
    exact e.symm
  exact C.old_zero (C.keep hi hj he)

theorem old_inj (hx : x ∈ C.marked) (hy : y ∈ C.marked) (he : C.old x = C.old y) : x = y := by
  apply C.tag_inj hx hy
  apply root_inj n
  rw [← C.eq_root hx,← C.eq_root hy,he]

theorem step_pos (hx : x ∈ C.marked) (hi : i ∈ active x.val)
    (hy : C.pivot x i ∈ C.marked) : 0 < C.old (C.pivot x i) i :=
  C.old_pivot_pos hi fun h => (C.edge hi).ne (C.old_inj hx hy h.symm)

end Scene

end RankCompetition.NR01.Odd.Ten
