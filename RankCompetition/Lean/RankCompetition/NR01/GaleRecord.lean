module

public import RankCompetition.NR01.GaleCount

/-!
The mask for a transition from i to j records which alternating
patterns start or continue there. It also records states whose
entire support is contained in that transition.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Gale

open Bits

structure Event where
  first : ℕ
  second : ℕ
  contained : ℕ

abbrev Table := ℕ → ℕ → Event

structure Node where
  last : ℕ
  live : ℕ
  seen : ℕ
  twice : ℕ

variable (e : Table) (s : Node) (i j k : ℕ)

def stamp (e : Table) (i j k : ℕ) :=
  let a := ((e i j).first &&& (e k k).second) % 2^127
  if (e i j).contained.testBit k then a+2^127 else a

def watch (s : Node) := s.twice % 2^127 + 2^127

theorem stamp_lt : stamp e i j k < 2^128 := by
  have h := Nat.mod_lt ((e i j).first &&& (e k k).second) (show 0 < 2^127 by decide)
  simp only [stamp]
  split <;> omega

theorem watch_lt : watch s < 2^128 := by
  have h := Nat.mod_lt s.twice (show 0 < 2^127 by decide)
  unfold watch
  omega

theorem watches (m : ℕ) (hm : m < 127) :
    (watch s).testBit m = s.twice.testBit m := by
  have he : watch s % 2^127 = s.twice % 2^127 := by
    unfold watch
    rw [Nat.add_mod_right,Nat.mod_mod]
  have hw := congrArg (fun x : ℕ => x.testBit m) he
  change ((watch s % 2^127).testBit m) = ((s.twice % 2^127).testBit m) at hw
  rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow] at hw
  simpa only [decide_eq_true hm,Bool.true_and] using hw

def Retain (k : ℕ) : Prop :=
  s.live.testBit k ∧ ¬ (e s.last j).contained.testBit k ∧
    ∀ m < 127, s.twice.testBit m → (e s.last j).first.testBit m →
      ¬ (e k k).second.testBit m

theorem not_hit (ha : Retain e s j k) :
    (watch s &&& stamp e s.last j k) = 0 := by
  rw [stamp,ite_eq_right ha.2.1]
  apply Nat.eq_of_testBit_eq
  intro m
  by_cases hm : m < 127
  · rw [Nat.testBit_and,watches s m hm,Nat.testBit_mod_two_pow,Nat.testBit_and]
    have := ha.2.2 m hm
    simp [hm]
    simpa using this
  rw [Nat.testBit_and,Nat.testBit_mod_two_pow]
  simp [hm]

def strip (i j : ℕ) := vec 160 32 (stamp e i j)

def matrix (i : ℕ) := vec (160*32) 32 (strip e i)

theorem matrix_get (hi : j < 32) (hj : k < 32) :
    get 160 (matrix e i) (32*j+k) = stamp e i j k :=
  get_pack (w:=160) (u:=stamp e i) (fun _ _ _ _ =>
    (stamp_lt ..).trans_le (by decide : (2:ℕ)^128 ≤ 2^160)) hi hj

theorem matrix_lt (l : ℕ) (hl : l < 1024) :
    get 160 (matrix e i) l < 2^128 := by
  rw [← Nat.div_add_mod l 32,matrix_get _ _ _ _ (by omega) (by omega)]
  exact stamp_lt ..

end RankCompetition.NR01.Gale
