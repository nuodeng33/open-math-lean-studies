module

public import RankCompetition.NR01.GaleScan

/-!
A lower bound on future options is sufficient to retain a branch.
Raw rows may be supplied in advance, provided every bit plane agrees
with the table definition.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Gale

open Bits

def board (e : Table) (s : Node) :=
  Bits.clear 160 1024 (query (matrix e s.last) s)

def room (s : Node) (board d : ℕ) := s.live &&& enough 160 board d

def advance (e : Table) (s : Node) (board j : ℕ) : Node :=
  let row := e s.last j
  ⟨j,gather 160 32 (board >>> (5120*j)),
    s.seen ||| row.first,s.twice ||| (s.seen &&& row.second)⟩

variable {e : Table} {s : Node} {j k : ℕ}

theorem kept (hj : j < 32) (hk : k < 32) (h : Retain e s j k) :
    (advance e s (board e s) j).live.testBit k := by
  change (gather 160 32 (_ >>> (5120*j))).testBit k = true
  rw [gather_bit (by decide) hk,Nat.testBit_shiftRight, show 5120*j+160*k=160*(32*j+k)+0 by ring,
    ← get_bit (show 0 < 160 by decide)]
  have he := (get_clear (by decide : 0 < 160)
    (query_lt s (matrix e s.last)) (show 32*j+k < 1024 by omega)).mpr
      (free_cell e s hj hk h)
  unfold board
  rw [he]
  decide

theorem room_at (hj : j < 32) (ha : s.live.testBit j)
    {U : Finset ℕ} (hu : ∀ k ∈ U, k < 32)
    (hs : ∀ k ∈ U, Retain e s j k) :
    (room s (board e s) U.card).testBit j := by
  rw [room,Nat.testBit_and,ha,Bool.true_and]
  exact includes (by decide : 6 ≤ 160) (query_lt s (matrix e s.last)) hj hu
    (fun k hk => free_cell e s hj (hu k hk) (hs k hk))

def every (P : ℕ → Bool) : ℕ → ℕ → Bool
  | 0,z => z == 0
  | fuel+1,z => if z == 0 then true else
      let j := Nat.log2 z
      P j && every P fuel (z ^^^ (1 <<< j))

theorem every_true {P : ℕ → Bool} {fuel z : ℕ} (h : every P fuel z = true)
    (hj : z.testBit j) : P j = true := by
  induction fuel generalizing z with
  | zero =>
    simp only [every,beq_iff_eq] at h
    simp [h] at hj
  | succ n ih =>
    have hn : z ≠ 0 := by rintro rfl; simp at hj
    simp only [every,beq_iff_eq,hn,ite_false,Bool.and_eq_true] at h
    by_cases he : z.log2 = j
    · exact he ▸ h.1
    apply ih h.2
    rw [Nat.testBit_xor,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow]
    simp [he,hj]

end RankCompetition.NR01.Gale
