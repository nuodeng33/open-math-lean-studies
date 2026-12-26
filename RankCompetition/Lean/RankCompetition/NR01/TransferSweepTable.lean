module

public import RankCompetition.NR01.TransferSweepLevels

/-! For up to eighteen labels, choose a level at most three
below the size of a generic active set. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Module Real
open scoped Classical

namespace RankCompetition.NR01.Transfer.Fibers
open Odd.Slice

def levelLimit : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => 2
  | 3 => 3
  | 4 => 4
  | 5 => 6
  | 6 => 10
  | 7 => 17
  | 8 => 28
  | 9 => 42
  | 10 => 70
  | 11 => 110
  | 12 => 176
  | 13 => 321
  | 14 => 500
  | 15 => 750
  | 16 => 1144
  | 17 => 1944
  | _ => 3182

def level (m d : ℕ) :=
  d - min (m-d) (min ((d+1)/2) (if m ≤ 7 then 1 else if m ≤ 12 then 2 else 3))

def q (m k : ℕ) :=
  if k ≤ m then m.factorial / (k.factorial * (m-k).factorial) else 0

lemma q_eq (m k : ℕ) : q m k = m.choose k := by
  unfold q
  split
  · exact (Nat.choose_eq_factorial_div_factorial (by assumption)).symm
  exact (Nat.choose_eq_zero_of_lt (by omega)).symm

def testSize (m d : ℕ) :=
  let k := level m d
  2*q m k < (levelLimit m + 1)*(q (d/2) (d-k) + q ((d+1)/2) (d-k))

instance (m d : ℕ) : Decidable (testSize m d) := by unfold testSize;infer_instance

set_option maxHeartbeats 600000 in
theorem checked_size : ∀ m d : Fin 19, d ≤ m → testSize m.val d.val := by decide

theorem small_space {I : Type*} [Fintype I] (hr : Fintype.card I ≤ 18) :
    SpaceBound I (levelLimit (Fintype.card I)) := by
  apply level_bound
  intro d hd
  have ht := checked_size ⟨Fintype.card I,by omega⟩ ⟨d,by omega⟩ hd
  refine ⟨level (Fintype.card I) d, Nat.sub_le _ _,?_⟩
  simpa only [testSize,q_eq,central] using ht

theorem check_limits : ∀ a b : Fin 19,
    3*a.val ≤ 2*(a.val+b.val) → 3*b.val ≤ 2*(a.val+b.val) →
    7 ≤ a.val+b.val → a.val+b.val ≤ 27 →
    8*(2*(levelLimit a.val+levelLimit b.val)-2)^2 ≤
      (8+(a.val+b.val)%2)*2^(a.val+b.val) := by decide

end RankCompetition.NR01.Transfer.Fibers
