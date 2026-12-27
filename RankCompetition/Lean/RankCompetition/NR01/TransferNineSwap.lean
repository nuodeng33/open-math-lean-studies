module

public import RankCompetition.NR01.TransferNineSlots

/-! Relabeling two coordinates acts on the packed family
by moving the masks using just one of the two labels. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset RankCompetition.NR01.Odd.Slice
open scoped Classical

namespace RankCompetition.NR01.Odd.Nine

def exchange (x a b : ℕ) :=
  let u := x &&& slot a
  let v := x &&& slot b
  let d := 5*(2^b-2^a)
  (x ^^^ u ^^^ v) ||| (removeBits u v <<< d) ||| (removeBits v u >>> d)

lemma code_add {i : Label} {S : Pattern} (hi : i ∉ S) :
    code (insert i S) = 2^i.val + code S := by
  have ht (A : Pattern) : code A = ∑ j ∈ A, 2^j.val := by
    rw [code,pack,← List.sum_toFinset _ ((A.image Fin.val).sort_nodup _),sort_toFinset,
      sum_image Fin.val_injective.injOn]
  rw [ht,ht,sum_insert hi]

lemma swap_mask {a b : Label} {S : Pattern} (ha : a ∈ S) (hb : b ∉ S) :
    S.image (Equiv.swap a b) = insert b (S.erase a) := by
  have hh : (S.erase a).image (Equiv.swap a b) = S.erase a := by
    have he (i : Label) (hi : i ∈ S.erase a) : Equiv.swap a b i = i :=
      Equiv.swap_apply_of_ne_of_ne (mem_erase.mp hi).1
        (fun e => hb (e ▸ (mem_erase.mp hi).2))
    ext i
    constructor
    · intro hi
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      rw [he j hj]
      exact hj
    exact fun hi => mem_image.mpr ⟨i,hi,he i hi⟩
  conv_lhs => arg 2; rw [← insert_erase ha]
  rw [image_insert,Equiv.swap_apply_left,hh]

lemma swap_both {a b : Label} {S : Pattern} (h : a ∈ S ↔ b ∈ S) :
    S.image (Equiv.swap a b) = S := by
  have hi (i : Label) (hi : i ∈ S) : Equiv.swap a b i ∈ S := by
    by_cases ha : i = a
    · rw [ha,Equiv.swap_apply_left];exact h.mp (ha ▸ hi)
    by_cases hb : i = b
    · rw [hb,Equiv.swap_apply_right];exact h.mpr (hb ▸ hi)
    rw [Equiv.swap_apply_of_ne_of_ne ha hb]
    exact hi
  exact eq_of_subset_of_card_le (fun _ h' => by
    obtain ⟨i,hv,rfl⟩ := mem_image.mp h'
    exact hi i hv) (by rw [card_image_of_injective _ (Equiv.swap a b).injective])

lemma swap_index {a b : Label} {S : Pattern} (ha : a ∈ S) (hb : b ∉ S) :
    index (S.image (Equiv.swap a b)) + 5*2^a.val = index S + 5*2^b.val := by
  have he : code S = 2^a.val + code (S.erase a) := by
    rw [← code_add (notMem_erase _ _),insert_erase ha]
  rw [swap_mask ha hb,index,index,code_add (fun h => hb (mem_erase.mp h).2),he]
  omega

lemma swap_field {x : ℕ} {S : Pattern} {a b : Label} (hab : a.val ≤ b.val)
    (h : x.testBit (index S) = true) :
    (exchange x a.val b.val).testBit (index (S.image (Equiv.swap a b))) = true := by
  have hu (i : Label) : (x &&& slot i.val).testBit (index S) = true ↔ i ∈ S := by
    rw [Nat.testBit_and,Bool.and_eq_true,h,slot_test];simp
  have hh : 2^a.val ≤ (2:ℕ)^b.val := Nat.pow_le_pow_right (by decide) hab
  unfold exchange
  dsimp only
  rw [Nat.testBit_or,Nat.testBit_or,Bool.or_eq_true,Bool.or_eq_true]
  by_cases he : a ∈ S ↔ b ∈ S
  · left
    left
    have hv := Bool.eq_iff_iff.mpr ((hu a).trans (he.trans (hu b).symm))
    rw [swap_both he,Nat.testBit_xor,Nat.testBit_xor,h,hv]
    cases (x &&& slot b.val).testBit (index S) <;> decide
  by_cases ha : a ∈ S
  · left
    right
    have hb : b ∉ S := fun h' => he (iff_of_true ha h')
    have hm := swap_index ha hb
    rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,
      show index (S.image (Equiv.swap a b))-5*(2^b.val-2^a.val) = index S by omega,
      remove_test,hu,Ne,hu]
    exact ⟨by omega,ha,hb⟩
  right
  have hb : b ∈ S := by by_contra h';exact he (iff_of_false ha h')
  have hm := swap_index hb ha
  rw [Equiv.swap_comm] at hm
  rw [Nat.testBit_shiftRight,
    show 5*(2^b.val-2^a.val)+index (S.image (Equiv.swap a b)) = index S by omega,remove_test,hu,Ne,hu]
  exact ⟨hb,ha⟩

end RankCompetition.NR01.Odd.Nine
