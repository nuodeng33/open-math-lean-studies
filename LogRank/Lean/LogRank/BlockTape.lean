module

public import LogRank.BlockTapeCommon

/-! Monotone prefixes of short total length hitting every dense set. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.BlockLift

open Finset
variable {n : ℕ}

def tapeSlice (w : TapeLine n n) (k : ℕ) : Finset (Fin n) :=
  if h : k < n then univ.image (w ⟨k,h⟩) else ∅

def tapePrefix (w : TapeLine n n) (t : ℕ) : Finset (Fin n) :=
  (range (t+1)).biUnion (tapeSlice w)

theorem tapePrefix_card (w : TapeLine n n) (t : ℕ) :
    (tapePrefix w t).card ≤ 512*(t+1) := by
  have hc (k : ℕ) (_ : k ∈ range (t+1)) : (tapeSlice w k).card ≤ 512 := by
    unfold tapeSlice
    split
    · exact card_image_le.trans (by rw [card_univ, Fintype.card_fin])
    simp
  apply (card_biUnion_le_card_mul _ _ _ hc).trans
  rw [card_range, Nat.mul_comm]

theorem tapePrefix_mono (w : TapeLine n n) : Monotone (tapePrefix w) := by
  intro a b hab x hx
  obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hx
  exact mem_biUnion.mpr ⟨i, mem_range.mpr ((mem_range.mp hi).trans_le
    (Nat.add_le_add_right hab 1)), hx⟩

theorem tapePrefix_hit (w : TapeLine n n) (S : Finset (Fin n)) (h : tapeDelay S w < n) :
    (tapePrefix w (tapeDelay S w) ∩ S).Nonempty := by
  obtain ⟨i,hi,b,hb⟩ := tapeDelay_hit S w h
  refine ⟨w i b, mem_inter.mpr ⟨mem_biUnion.mpr ⟨i.val, mem_range.mpr (by omega), ?_⟩, hb⟩⟩
  have he : tapeSlice w i.val = univ.image (w i) := by simp [tapeSlice]
  rw [he]
  exact mem_image.mpr ⟨b, mem_univ _, rfl⟩

theorem tapes {n : ℕ} (hn : 0 < n) :
    ∃ (P : Fin n → ℕ → Finset (Fin n)) (m : Finset (Fin n) → Fin n → ℕ),
      (∀ j t, (P j t).card ≤ 512*(t+1)) ∧ (∀ j, Monotone (P j)) ∧
      ∀ S : Finset (Fin n), n ≤ 64*S.card →
        (∑ j, m S j) < n ∧ ∀ j, (P j (m S j) ∩ S).Nonempty := by
  obtain ⟨w,hw⟩ := common_tape hn
  refine ⟨fun j => tapePrefix (w j), fun S j => tapeDelay S (w j),
    fun j => tapePrefix_card (w j), fun j => tapePrefix_mono (w j), fun S hs => ?_⟩
  refine ⟨hw S hs, fun j => tapePrefix_hit (w j) S ?_⟩
  exact lt_of_le_of_lt
    (single_le_sum (f := fun i => tapeDelay S (w i)) (fun _ _ => Nat.zero_le _) (mem_univ j))
    (hw S hs)

end LogRank.BlockLift
