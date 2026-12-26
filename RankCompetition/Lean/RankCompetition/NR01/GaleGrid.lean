module

public import RankCompetition.NR01.GaleSequence

/-!
Evaluate a whole row by repeating its first field across all columns and masking the result.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Gale

open Bits

def secondMask (e : Table) := vec 160 32 fun k => (e k k).second % 2^127

def line (e : Table) (i j : ℕ) :=
  let u := e i j
  (rep 160 32 * (u.first % 2^127) &&& secondMask e) +
    spread 160 32 (u.contained % 2^32) * 2^127

def grid (e : Table) (i : ℕ) := vec (160*32) 32 (line e i)

theorem vec_add (w t : ℕ) (f g : ℕ → ℕ) :
    vec w t f + vec w t g = vec w t (fun k => f k + g k) := by
  induction t generalizing f g with
  | zero => simp [vec]
  | succ t ih =>
    rw [step,step,step,add_add_add_comm,← mul_add,ih]

theorem first_fields (e : Table) (x : ℕ) :
    (rep 160 32 * (x % 2^127) &&& secondMask e) =
      vec 160 32 (fun k => (x &&& (e k k).second) % 2^127) := by
  have hs (y : ℕ) : y % 2^127 < 2^160 :=
    (Nat.mod_lt _ (by decide : 0 < (2:ℕ)^127)).trans_le (by decide)
  have h (k : ℕ) (_ : k < 32) := hs (e k k).second
  apply get_eq (Nat.and_le_right.trans_lt (vec_lt h))
    (vec_lt (fun _ _ => hs _)) _ (by decide)
  intro k hk
  rw [get_and,get_vec h hk,get_rep_mul (hs _) hk,get_vec (fun _ _ => hs _) hk,
    Nat.and_mod_two_pow]

theorem cover_fields (x : ℕ) : spread 160 32 (x % 2^32) =
    vec 160 32 (fun k => if x.testBit k then 1 else 0) := by
  have h (k : ℕ) (_ : k < 32) : (if x.testBit k then 1 else 0 : ℕ) < 2^160 := by
    split <;> decide
  apply get_eq (spread_lt (by decide) ..) (vec_lt h) _ (by decide)
  intro k hk
  have hl : x % 2^32 < 2^(160-1) :=
    (Nat.mod_lt _ (by decide : 0 < (2:ℕ)^32)).trans_le (by decide)
  rw [get_spread (by decide) hl hk,get_vec h hk]
  have he := one_bit (x % 2^32) k
  rw [Nat.testBit_mod_two_pow,decide_eq_true hk,Bool.true_and] at he
  have hh := get_lt 1 (x % 2^32) k
  split <;> simp_all
  omega

theorem line_eq (e : Table) (i j : ℕ) : line e i j = strip e i j := by
  simp only [line,strip,first_fields,cover_fields,vec_mul,vec_add]
  congr 1
  funext k
  unfold stamp
  split <;> simp

theorem grid_eq (e : Table) (i : ℕ) : grid e i = matrix e i := by
  rw [grid,matrix,show line e i = strip e i from funext (line_eq e i)]

end RankCompetition.NR01.Gale
