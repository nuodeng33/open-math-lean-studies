module

public import RankCompetition.NR01.CapFeatures
public import RankCompetition.NR01.CapDanger

/-!
Interpret the simultaneous counts as the actual number of centers in a six-set of labels.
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

theorem tally_spec {m : ℕ} (ht : hit t m) (xs : List ℕ) (d : ℕ) :
    hit t (tally m d xs) ↔ d ≤ (xs.filter fun v => v.testBit t).length := by
  induction xs generalizing d with
  | nil =>
    cases d
    · simp [tally,ht]
    simp [tally,hit]
  | cons x xs ih =>
    cases d with
    | zero => simp [tally,ht]
    | succ d =>
      rw [tally,hit,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_and,Bool.and_eq_true]
      have h₁ := ih d
      have h₂ := ih (d+1)
      unfold hit at h₁ h₂
      rw [h₁,h₂]
      cases hx : x.testBit t <;> simp [hx]
      omega

theorem exact_spec {m : ℕ} (ht : hit t m) (xs : List ℕ) (d : ℕ) :
    hit t (exactMask m d xs) ↔ (xs.filter fun v => v.testBit t).length = d := by
  by_cases h : hit t (tally m d xs)
  · have hx := (tally_spec ht xs d).mp h
    rw [exactMask,hit_minus h,tally_spec ht]
    omega
  have hz := mt (tally_spec ht xs d).mpr h
  have he := Bool.eq_false_iff.mpr h
  exact iff_of_false (by simp [hit,exactMask,minus,Nat.testBit_xor,Nat.testBit_and,he])
    (by omega)

def selected (A : Family) (U : Face) := U.filter fun j => U.erase j ∈ A

theorem selected_card (ha : Frame A) (hu : U.card = 6) :
    (selected A U).card = (block A U).card := by
  have hs : selected A U ⊆ U := filter_subset _ _
  rw [block_exact ha hs hu (fun i hi => by simp [selected,hi]),members_card hs]

theorem keys_selected (b : BitRow bs w t) (p : ℕ) (hu : U.card = 6) :
    ((keys (code U)).filter fun j => (see p bs (code U ^^^ 2^j)).testBit t)
      = keys (code (selected (maskSets p w) U)) := by
  rw [keys,keys,List.filter_filter]
  apply List.filter_congr
  intro i hi
  let j : Label := ⟨i,List.mem_range.mp hi⟩
  apply Bool.eq_iff_iff.mpr
  rw [Bool.and_eq_true,test_code _ j,test_code _ j,selected,mem_filter]
  rw [and_comm]
  refine and_congr_right fun hj => ?_
  change hit t (see p bs (code U ^^^ 2^j.val)) ↔ _
  rw [← omit_at hj]
  exact see_iff b p (by rw [card_erase_of_mem hj,hu])

theorem weight_exact (b : BitRow bs w t) (ha : Frame (maskSets p w))
    (hu : U.card = 6) (d : ℕ) :
    hit t (weight (full bs) (see p bs) (code U) d) ↔ (block (maskSets p w) U).card = d := by
  have he : (code U < 1024 && (keys (code U)).length == 6) = true := by
    rw [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,keys_length,decode_code]
    exact ⟨code_lt _,hu⟩
  rw [weight,ite_eq_left he,exact_spec b.active,List.filter_map,List.length_map]
  change ((keys (code U)).filter fun j => (see p bs (code U ^^^ 2^j)).testBit t).length = d ↔ _
  rw [keys_selected b p hu,keys_length,decode_code,selected_card ha hu]

end RankCompetition.NR01.Odd.Ten.Verify
