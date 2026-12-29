module

public import RankCompetition.TR05.JetClusterBatch

/-!
Use alternate high rows among the first twice as many indices as the
remainder. Each of those indices sends its pairs and triples to a
distinct later receiver. The high rows put one additional pair at zero.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.TR05.Jet.Cluster.EdgeEven

structure Limits (A q s : ℕ) : Prop where
  rows : 6 ≤ A
  wide : 3*A ≤ q
  rem : 0 < s
  gap : 4*s < A

variable {A q s : ℕ}

def high (s : ℕ) (i : Fin A) : ℕ := if i.val < 2*s ∧ i.val%2=1 then 1 else 0

def size (q s : ℕ) (i : Fin A) := q + high s i

theorem high_cases (s : ℕ) (i : Fin A) : high s i = 0 ∨ high s i = 1 := by
  unfold high
  split <;> simp

theorem high_sum (h : 2*s ≤ A) : (∑ i : Fin A, high s i) = s := by
  induction s with
  | zero => simp [high]
  | succ s ih =>
    let j : Fin A := ⟨2*s+1,by omega⟩
    have he (i : Fin A) : high (s+1) i = high s i + if i=j then 1 else 0 := by
      simp only [show i=j ↔ i.val=2*s+1 from Fin.ext_iff]
      unfold high
      split_ifs <;> omega
    simp only [he,sum_add_distrib,ih (by omega)]
    simp

variable (H : Limits A q s)

def up (i : Fin A) : Fin A :=
  ⟨if i.val+1 < A then i.val+1 else 0,by split <;> omega⟩

def down (i : Fin A) : Fin A :=
  ⟨if i.val=0 then A-1 else i.val-1,by split <;> omega⟩

def cycle (A : ℕ) : Equiv.Perm (Fin A) where
  toFun := up
  invFun := down
  left_inv i := by
    apply Fin.ext
    by_cases h : i.val+1 < A
    · simp [up,down,h]
    simp [up,down,h]
    omega
  right_inv i := by apply Fin.ext; simp only [up,down];split_ifs <;> omega

namespace Limits

def root : Fin A := ⟨0,by have := H.rows;omega⟩

def target (i : Fin A) : Fin A :=
  ⟨if i.val < 2*s then 2*s+1+i.val else 0,by have := H.gap;split <;> omega⟩

include H

theorem different (i : Fin A) : cycle A i ≠ i := by
  have := H.rows
  intro he
  have hi : (up i).val = i.val := congrArg Fin.val he
  dsimp only [up] at hi
  split at hi <;> omega

theorem active (i : Fin A) (hi : i.val < 2*s) :
    high s i + high s (cycle A i) = 1 ∧
    0 < (cycle A i).val ∧ (cycle A i).val ≤ 2*s := by
  have := H.gap
  have he : (cycle A i).val = i.val+1 := ite_eq_left (by omega)
  simp only [high,he]
  split_ifs <;> omega

omit H in
theorem passive (i : Fin A) (hi : 2*s ≤ i.val) :
    high s i = 0 ∧ high s (cycle A i) = 0 := by
  change high s i = 0 ∧ high s (up i) = 0
  by_cases h : i.val+1 < A
  · simp [high,up,h,show ¬i.val < 2*s by omega,show ¬i.val+1 < 2*s by omega]
  simp [high,up,h,show ¬i.val < 2*s by omega]

theorem total : (∑ i : Fin A, size q s i) = A*q+s := by
  have := H.gap
  simp [size,sum_add_distrib,high_sum (by omega : 2*s ≤ A)]

end Limits

def bulk (q s : ℕ) (i : Fin A) := if i.val < 2*s then q-high s i else 0
def singles (q s : ℕ) (i : Fin A) := if i.val < 2*s then 0 else q

def triples (q s : ℕ) (i : Fin A) :=
  if i.val < 2*s then A/2-1+(bulk q s i-3*(A/2-1))%2 else 0

def pairs (q s : ℕ) (i : Fin A) := (bulk q s i-3*triples q s i)/2

def cost (q s : ℕ) (i : Fin A) := pairs q s i + 4*triples q s i

namespace Limits
include H

theorem split (i : Fin A) :
    2*pairs q s i + 3*triples q s i = bulk q s i ∧
    singles q s i + 2*high s i + bulk q s i = size q s i ∧
    bulk q s i ≤ q ∧ cost q s i ≤ q-s ∧
    (i.val < 2*s → A+s-3 ≤ 3*triples q s i) := by
  have := H.rows
  have := H.wide
  have := H.gap
  have := high_cases s i
  by_cases h : i.val < 2*s
  · simp only [cost,pairs,triples,singles,bulk,ite_eq_left h,size]
    omega
  simp [cost,pairs,triples,singles,bulk,h,size,high]

end Limits

end RankCompetition.TR05.Jet.Cluster.EdgeEven
