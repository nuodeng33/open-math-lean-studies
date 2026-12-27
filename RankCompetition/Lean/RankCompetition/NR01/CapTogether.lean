module

public import RankCompetition.NR01.CapFlat

/-!
A necessary condition for two flat transverse directions, evaluated on all candidate cuts at once.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Odd.Ten.Verify

open Nine (code test_code code_inj code_lt code_insert)

variable {A H : Family} {U L X Y : Face} {i k : Label}
    {bs : List Chunk} {p w t : ℕ}

theorem code_remove (U V : Face) : code (U \ V) = minus (code U) (code V) := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 10
  · let i : Label := ⟨k,hk⟩
    apply Bool.eq_iff_iff.mpr
    change (code (U \ V)).testBit i.val = true ↔ (minus _ _).testBit i.val = true
    rw [test_code,mem_sdiff]
    by_cases h : i ∈ U
    · rw [and_iff_right h]
      exact (not_congr (test_code V i).symm).trans (hit_minus ((test_code _ i).mpr h)).symm
    have ht := Bool.eq_false_iff.mpr (mt (test_code _ i).mp h)
    simp [minus,ht,h,Nat.testBit_and]
  have h (D : Face) : (code D).testBit k = false :=
    Nat.testBit_lt_two_pow ((code_lt D).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
  rw [h,minus,Nat.testBit_xor,Nat.testBit_and,h,h]
  rfl

theorem code_all : code (univ : Face) = 1023 := by
  have he : decode 1023 = univ := by
    ext i
    rw [decode,mem_filter,and_iff_right (mem_univ _),show (1023 : ℕ) = 2^10-1 from rfl,
      Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
    exact iff_of_true i.isLt (mem_univ _)
  rw [← he]
  exact name_of_lt (by decide)

theorem same_bit (b : BitRow bs w t) (ha : Frame (maskSets p w))
    (hl : L ⊆ U) (hb : block (maskSets p w) U = members U L)
    (hn : (block (maskSets p w) U).Nonempty)
    (hk : k ∈ transverse (maskSets p w) U)
    (hf : flat (maskSets p w) U k) :
    hit t (together p bs (code U) (code L) k.val) := by
  obtain ⟨e,he,hz⟩ := flat_exit ha hk hn hf
  rw [together,← code_all,← code_remove,pos_any]
  refine ⟨e,mem_sdiff.mpr ⟨mem_univ _,he⟩,(pos_all b.active).mpr ?_⟩
  intro i hi
  have hv : U.erase i ∈ block (maskSets p w) U := by
    rw [hb]
    exact mem_image_of_mem (fun i => U.erase i) hi
  have hkx := (mem_filter.mp hk).2 _ hv
  rw [← omit_at (hl hi),← omit_at hkx,Nat.or_comm,← code_insert]
  exact (see_iff b p (ha.complete _ (hz _ hv))).mpr (hz _ hv)

theorem hit_twice {f : ℕ → ℕ} (hs : 2 ≤ (U.filter fun i => hit t (f i.val)).card) :
    hit t (twice (keys (code U)) f) := by
  obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.mp hs
  obtain ⟨hi,h₁⟩ := mem_filter.mp hi
  obtain ⟨hj,h₂⟩ := mem_filter.mp hj
  refine hit_any.mpr ⟨i.val,keys_mem.mpr hi,?_⟩
  rw [hit,Nat.testBit_and,Bool.and_eq_true]
  exact ⟨h₁,hit_any.mpr ⟨j.val,List.mem_filter.mpr ⟨keys_mem.mpr hj,
    bne_iff_ne.mpr (Fin.val_injective.ne (Ne.symm hij))⟩,h₂⟩⟩

end RankCompetition.NR01.Odd.Ten.Verify
