module

public import RankCompetition.NR01.ShadowBoundary

/-!
# Coordinate cycles on two-dimensional faces
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Slice

variable {I : Type*} [Fintype I] {W : Submodule ℝ (I → ℝ)} {b : I → ℝ}

/-- The cyclically ordered labels of the edges of a two-face. -/
structure Belt (W : Submodule ℝ (I → ℝ)) (b : I → ℝ)
    (S : Finset I) (m : ℕ) [NeZero m] where
  d : Fin m → I
  pt : Fin m → Points W b
  lo : 3 ≤ m
  hi : m ≤ 7
  size : S.card = 3
  injective : Function.Injective d
  off : ∀ r, d r ∉ S
  act : ∀ r, active (pt r).val = insert (d r) (insert (d (r + 1)) S)

namespace FiveSlice

variable (F : FiveSlice W b) {S : Finset I} {x : Points W b} {i j : I}

include F in
theorem belt (hs : S.card = 3)
    (hS : active x.val = insert i (insert j S)) (hx : i ∉ S) (hy : j ∉ S)
    (hne : i ≠ j) :
    ∃ (m : ℕ) (_ : NeZero m) (C : Belt W b S m), C.pt 0 = x ∧ C.d 0 = i ∧ C.d 1 = j := by
  obtain ⟨v,d,hv,hi,hj,he,hf⟩ := F.walk hS hx hy hne
  obtain ⟨m,hl,hu,hd,hm⟩ := F.closes hs he hf
  let : NeZero m := ⟨by omega⟩
  have hn (k : Fin m) : d (k+1).val = d (k.val+1) := by
    rw [Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt (show 1 < m by omega)]
    by_cases h : k.val + 1 < m
    · rw [Nat.mod_eq_of_lt h]
    rw [show k.val + 1 = m by omega,Nat.mod_self,hd]
  let C : Belt W b S m := {
    d := fun k => d k.val
    pt := fun k => v k.val
    lo := hl
    hi := hu
    size := hs
    injective := by
      intro r s e
      rcases lt_trichotomy r.val s.val with h|h|h
      · exact (hm _ s.isLt _ h e.symm).elim
      · exact Fin.ext h
      exact (hm _ r.isLt _ h e).elim
    off := fun k => (he _).2.1
    act := fun k => by rw [(he k.val).1,hn]
  }
  refine ⟨m,‹NeZero m›,C,hv,hi,?_⟩
  change d (1 : Fin m).val = j
  rw [Fin.val_one',Nat.mod_eq_of_lt (show 1 < m by omega),hj]

end FiveSlice

namespace Belt

variable {S : Finset I} {m : ℕ} [NeZero m] (C : Belt W b S m) (F : FiveSlice W b)

theorem mem (r : Fin m) : S ⊆ active (C.pt r).val := by
  rw [C.act]
  exact (subset_insert _ _).trans (subset_insert _ _)

theorem first (r : Fin m) : C.d r ∈ active (C.pt r).val := by
  rw [C.act]
  exact mem_insert_self _ _

theorem second (r : Fin m) : C.d (r+1) ∈ active (C.pt r).val := by
  rw [C.act]
  exact mem_insert_of_mem (mem_insert_self _ _)

theorem not_adjacent (r s : Fin m) (h : s ≠ r) (h' : s ≠ r + 1) :
    C.d s ∉ active (C.pt r).val := by
  rw [C.act]
  intro e
  exact C.off s ((mem_insert.mp ((mem_insert.mp e).resolve_left
    (fun he => h (C.injective he)))).resolve_left (fun he => h' (C.injective he)))

theorem sep (r : Fin m) : C.d r ≠ C.d (r+1) ∧ C.d r ≠ C.d (r+1+1) := by
  have h : r ≠ r+1 ∧ r ≠ r+1+1 := by
    have hl := C.lo
    have inc (k : Fin m) : (k+1).val = k.val + 1 ∨ (k+1).val = 0 ∧ k.val+1=m := by
      rw [Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt (show 1 < m by omega)]
      by_cases ht : k.val + 1 < m
      · exact Or.inl (Nat.mod_eq_of_lt ht)
      rw [show k.val + 1 = m by omega,Nat.mod_self]
      exact Or.inr ⟨rfl,rfl⟩
    have := inc r
    have := inc (r+1)
    omega
  exact ⟨fun e => h.1 (C.injective e),fun e => h.2 (C.injective e)⟩

theorem advance (r : Fin m) : F.next (C.pt r) (C.d r) = C.pt (r+1) := by
  apply F.unique (C.first r)
  · rw [C.act]
    exact fun e => C.off _ ((mem_insert.mp ((mem_insert.mp e).resolve_left
      (C.sep r).1)).resolve_left (C.sep r).2)
  intro k hk ne
  rw [C.act] at hk
  rw [C.act]
  rcases (mem_insert.mp ((mem_insert.mp hk).resolve_left ne)) with h|h
  · exact mem_insert.mpr (Or.inl h)
  exact mem_insert_of_mem (mem_insert_of_mem h)

theorem retreat (r : Fin m) : F.next (C.pt r) (C.d (r+1)) = C.pt (r-1) := by
  have ha := C.advance F (r-1)
  rw [sub_add_cancel] at ha
  have he : F.add (C.pt (r-1)) (C.d (r-1)) = C.d (r+1) := by
    apply F.add_of_new (C.first _)
    · have hn := C.sep (r-1)
      rw [sub_add_cancel] at hn
      rw [C.act,sub_add_cancel]
      exact fun e => C.off _ ((mem_insert.mp ((mem_insert.mp e).resolve_left
        hn.2.symm)).resolve_left (C.sep r).1.symm)
    rw [ha]
    exact C.second _
  have hb := F.back (C.first (r-1))
  rw [ha,he] at hb
  exact hb

include F in
theorem covers {v : Points W b} (hv : S ⊆ active v.val) : ∃ r, C.pt r = v := by
  refine F.face_induction (fun w => ∃ r, C.pt r = w) (C.mem 0) ⟨0,rfl⟩ ?_ hv
  intro w _ hw i hi hn
  obtain ⟨r,rfl⟩ := hw
  rw [C.act] at hi
  rcases mem_insert.mp hi with rfl|e
  · exact ⟨_,(C.advance F r).symm⟩
  obtain rfl := (mem_insert.mp e).resolve_right hn
  exact ⟨_,(C.retreat F r).symm⟩

include C F in
theorem count : (FiveSlice.onFace W b S).card = m := by
  have he : FiveSlice.used W b S = univ.image C.d := by
    ext i
    rw [FiveSlice.mem_used,mem_image]
    constructor
    · rintro ⟨hn,v,hi,hv⟩
      obtain ⟨r,rfl⟩ := C.covers F hv
      rw [C.act] at hi
      rcases mem_insert.mp hi with e|h
      · exact ⟨_,mem_univ _,e.symm⟩
      exact ⟨_,mem_univ _,((mem_insert.mp h).resolve_right hn).symm⟩
    rintro ⟨r,_,rfl⟩
    exact ⟨C.off _,_,C.first _,C.mem _⟩
  rw [F.three_count C.size,he,card_image_of_injective _ C.injective,card_univ,Fintype.card_fin]

end Belt
end RankCompetition.NR01.Odd.Slice
