module

public import RankCompetition.NR01.GalePartners

/-!
Every index still to be visited has at least as many compatible partners as there are other visits remaining. The two possible chronological orders are checked separately.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Gale

open Bits

variable {e : Table} {s : Node} {i j k d : ℕ} {f : ℕ → ℕ}

namespace Follows

variable (h : Follows e f i s) (c : Chain e f)

include h c

theorem pair_order (hi : i < j) (hj : j < k) (hk : k < 25) (m : ℕ) (hm : m < 127)
    (ht : s.twice.testBit m) (ha : (e (f j) (f j)).first.testBit m) :
    ¬ (e (f k) (f k)).second.testBit m := by
  obtain ⟨a,b,hab,hb,ha',hb'⟩ := h.second m hm ht
  exact c.avoid m a b (j-1) k hm hab (by omega) (by omega) hk ha' hb'
    (.inr (by rw [Nat.sub_add_cancel (by omega)];exact ha))

theorem pair_compatible (hi : i < j) (hj : j < 25) (hi' : i < k) (hk : k < 25)
    (hne : j ≠ k) : get 160 (partners e s) (32*f j+f k) = 1 := by
  have hf : f j ≠ f k := fun he => hne (c.distinct (mem_range.mpr hj) (mem_range.mpr hk) he)
  have h₀ : ¬ (1 <<< f j : ℕ).testBit (f k) := by
    rw [Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow]
    simp [hf]
  apply partners_at (c.low j hj) (c.low k hk)
  rcases lt_or_gt_of_ne hne with hl|hl
  · exact .inl ⟨h.live k hi' hk,h₀,h.pair_order c hi hl hk⟩
  refine .inr ⟨h.live k hi' hk,h₀,?_⟩
  intro m hm ht ha hb
  exact h.pair_order c hi' hl hj m hm ht hb ha

theorem trimmed (hd : d+i = 23) : Follows e f i (trim e s d) := by
  refine ⟨h.now,?_,h.first,h.second⟩
  intro j hi hj
  let V := (Ico (i+1) 25).erase j
  let T := V.image f
  have hv (k : ℕ) (hk : k ∈ V) : j ≠ k ∧ i < k ∧ k < 25 := by
    obtain ⟨hk,hb⟩ := mem_erase.mp hk
    exact ⟨Ne.symm hk,mem_Ico.mp hb⟩
  have hcard : T.card = d := by
    unfold T
    rw [card_image_of_injOn]
    · unfold V
      rw [card_erase_of_mem (s:=Ico (i+1) 25) (mem_Ico.mpr ⟨hi,hj⟩),Nat.card_Ico]
      omega
    intro k hk l hl
    exact c.distinct (mem_range.mpr (hv _ hk).2.2) (mem_range.mpr (hv _ hl).2.2)
  change (s.live &&& enough 160 (partners e s) d).testBit (f j) = true
  rw [Nat.testBit_and,h.live _ hi hj,Bool.true_and,← hcard]
  apply partners_enough (c.low j hj)
  · intro l hl
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hl
    exact c.low k (hv _ hk).2.2
  intro l hl
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hl
  obtain ⟨hne,hi',hk'⟩ := hv k hk
  exact h.pair_compatible c hi hj hi' hk' hne

end Follows

end RankCompetition.NR01.Gale
