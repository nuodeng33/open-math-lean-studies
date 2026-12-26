module

public import RankCompetition.NR01.GaleRecord

/-!
Test all ordered choices (j,k) following the current index.
Only the two-step history is needed. A new three-step history
rules out a later state that would finish an alternation.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Gale

open Bits
variable (e : Table) (s : Node) {j k : ℕ}

def barred (s : Node) := spread 160 32 ((s.live % 2^32) ^^^ (2^32-1))

theorem barred_get (hj : j < 32) : get 160 (barred s) j ≤ 1 := by
  rw [barred,spread,get_and]
  exact Nat.and_le_right.trans (get_rep (by decide) hj).le

theorem barred_free (hj : j < 32) (ha : s.live.testBit j) :
    get 160 (barred s) j = 0 := by
  have he : s.live % 2^32 ^^^ (2^32-1) < 2^159 := by
    have hx := Nat.mod_lt s.live (by decide : 0 < (2:ℕ)^32)
    exact (Nat.xor_lt_two_pow hx (by decide)).trans_le (by decide)
  rw [barred,get_spread (by decide) he hj]
  have h₁ : (2^32-1 : ℕ).testBit j = true := by
    rw [Nat.testBit_two_pow_sub_one]
    simp [hj]
  rw [Bits.get,one_mul,pow_one,Nat.shiftRight_eq_div_pow]
  have hh : (s.live % 2^32 ^^^ (2^32-1)).testBit j = false := by
    rw [Nat.testBit_xor,Nat.testBit_mod_two_pow,h₁]
    simp only [decide_eq_true hj,Bool.true_and,ha];rfl
  rw [Nat.testBit_eq_decide_div_mod_eq,decide_eq_false_iff_not] at hh
  omega

def query (m : ℕ) (s : Node) :=
  (rep 160 1024 * watch s &&& m) ||| rep (160*32) 32 * barred s

theorem get_query (m : ℕ) (hj : j < 32) (hk : k < 32) :
    get 160 (query m s) (32*j+k) =
    ((watch s &&& get 160 m (32*j+k)) ||| get 160 (barred s) k) := by
  rw [query,get_or,get_and,get_row (show barred s < 2^(160*32) from
    spread_lt (by decide) ..) hj hk,get_rep_mul ((watch_lt s).trans_le
    (by decide : (2:ℕ)^128 ≤ 2^160)) (by omega)]

theorem query_lt (m : ℕ) (l : ℕ) (hl : l < 1024) :
    get 160 (query m s) l < 2^159 := by
  have hi : l/32 < 32 := by omega
  have hj : l%32 < 32 := by omega
  rw [← Nat.div_add_mod l 32,get_query s m hi hj]
  apply Nat.or_lt_two_pow
  · exact Nat.and_le_left.trans_lt ((watch_lt s).trans_le (by decide))
  exact (barred_get s hj).trans_lt (by decide)

theorem free_cell (hj : j < 32) (hk : k < 32) (h : Retain e s j k) :
    get 160 (query (matrix e s.last) s) (32*j+k) = 0 := by
  rw [get_query _ _ hj hk,matrix_get _ _ _ _ hj hk,not_hit e s j k h,barred_free _ hk h.1]
  rfl

end RankCompetition.NR01.Gale
