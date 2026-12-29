module

public import RankCompetition.NR01.GaleEightCodes

/-! The punctured sign table covers every selected spoke. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Gale.Small

open RankCompetition.NR01.Odd Odd.Gon Transfer


open Classify

variable {r m d : ℕ} {s : Label r → Bool} {t : Label r → ℝ}

theorem bit_lt (a : Label r) : bit a.val < 2 ^ r := by
  rw [bit,Nat.shiftLeft_eq,one_mul]
  exact Nat.pow_lt_pow_right (by decide) a.isLt

theorem bit_eq (n : ℕ) : bit n = 2^n := by rw [bit,Nat.shiftLeft_eq,one_mul]

theorem pair_decode (a b : Label r) : decode r (duo a.val b.val) = {a,b} := by
  ext i
  simp only [decode,mem_filter,mem_univ,true_and,duo,Nat.testBit_or,Bool.or_eq_true,
    bit_iff,mem_insert,mem_singleton,Fin.ext_iff]
  simp [eq_comm]

theorem triple_decode (a b c : Label r) : decode r (trio a.val b.val c.val) = {a,b,c} := by
  ext i
  simp only [decode,mem_filter,mem_univ,true_and,trio,duo,Nat.testBit_or,Bool.or_eq_true,
    bit_iff,mem_insert,mem_singleton,Fin.ext_iff]
  simp [eq_comm,or_assoc]

theorem allowed_at {i : ℕ} (hi : i < 120) (h : raw i < 2^r) :
    (allowed r).testBit (10*i) = true := by
  rw [allowed,collect_iff]
  exact ⟨i,hi,by rw [bit_eq,ite_eq_left h,bit_iff]⟩

set_option maxHeartbeats 1000000 in
theorem marked (hr : r ≤ 8) (hm : m < 256) (hd : d < 256)
    (hc : Colors s m) (he : Ties t d) {U : Face r} (h : Spoke s t U) :
    ∃ i < 120, decode r (raw i) = U ∧ (mask r m d).testBit (10*i) = true := by
  let u : Label r → Fin 9 := Fin.castLE (by omega)
  rcases h with ⟨a,b,hab,ht,hs,rfl⟩ | ⟨a,b,c,hab,hbc,h₁,h₂,h₃,h₄,rfl⟩
  · have hab' : u a < u b := hab
    have hu := duo_slot hab'
    have hp : raw (place (duo a b)) = duo a b := hu.code
    have hlt : raw (place (duo a b)) < 2^r := by
      rw [hp]
      exact Nat.or_lt_two_pow (bit_lt a) (bit_lt b)
    refine ⟨place (duo a b),hu.lt,by rw [hp,pair_decode],?_⟩
    rw [mask,Nat.testBit_and,Bool.and_eq_true]
    refine ⟨?_,allowed_at (i := place (duo a b)) (r := r) hu.lt hlt⟩
    change (choices m d).testBit (10*place (duo (u a) (u b))) = true
    exact pair_hit hm hd hab' (mt (hc a b).mpr hs) ((he a b hab).mp ht)
  have hab' : u a < u b := hab
  have hbc' : u b < u c := hbc
  have hu := trio_slot hab' hbc'
  have hp : raw (place (trio a b c)) = trio a b c := hu.code
  have hlt : raw (place (trio a b c)) < 2^r := by
    rw [hp]
    exact Nat.or_lt_two_pow (Nat.or_lt_two_pow (bit_lt a) (bit_lt b)) (bit_lt c)
  refine ⟨place (trio a b c),hu.lt,by rw [hp,triple_decode],?_⟩
  rw [mask,Nat.testBit_and,Bool.and_eq_true]
  refine ⟨?_,allowed_at (i := place (trio a b c)) (r := r) hu.lt hlt⟩
  change (choices m d).testBit (10*place (trio (u a) (u b) (u c))) = true
  exact triple_hit hm hd hab' hbc' (mt (hc a b).mpr h₃) (mt (hc b c).mpr h₄)
    (mt (he a b hab).mpr h₁.ne) (mt (he b c hbc).mpr h₂.ne)

end RankCompetition.NR01.Gale.Small
