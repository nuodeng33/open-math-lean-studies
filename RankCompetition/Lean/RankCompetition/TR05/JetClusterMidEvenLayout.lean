module

public import RankCompetition.TR05.JetClusterMidEvenData

/-!
The primary permutation rotates by s rows. The three consecutive intervals
of length s consist of low sources, high sources, then the primary
receivers of those high sources.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.TR05.Jet.Cluster.MidEven

structure Model (A q s k : ℕ) where
  h : Range A q s
  b : High q s
  p : Supply A q s k
  safe : 0 < p.x → k*s ≠ s+1

variable {A q s k : ℕ}

def size (q s : ℕ) (i : Fin A) := if s ≤ i.val ∧ i.val < 2*s then q+1 else q

namespace Model
variable (G : Model A q s k)

include G in
theorem spread : 3*s+k*s ≤ A := G.p.spread

def nextRow (i : Fin A) : Fin A :=
  ⟨if i.val+s < A then i.val+s else i.val+s-A,by have := G.spread;split <;> omega⟩

def prevRow (i : Fin A) : Fin A :=
  ⟨if i.val < s then A+i.val-s else i.val-s,by have := G.spread;split <;> omega⟩

def f : Equiv.Perm (Fin A) where
  toFun := G.nextRow
  invFun := G.prevRow
  left_inv i := by
    apply Fin.ext
    have := G.spread
    simp only [nextRow,prevRow]
    split_ifs <;> omega
  right_inv i := by
    apply Fin.ext
    have := G.spread
    simp only [nextRow,prevRow]
    split_ifs <;> omega

theorem after (i : Fin A) :
    (G.f i).val = if i.val+s < A then i.val+s else i.val+s-A := rfl

theorem diff (i : Fin A) : G.f i ≠ i := by
  have := G.h.pos
  have := G.spread
  intro h
  have hi := congrArg Fin.val h
  rw [G.after] at hi
  split at hi <;> omega

def low (i : Fin s) : Fin A := ⟨i.val,by have := G.spread;omega⟩
def high (i : Fin s) : Fin A := ⟨s+i.val,by have := G.spread;omega⟩
def rest (i : Fin (A-2*s)) : Fin A := ⟨2*s+i.val,by have := G.spread;omega⟩

def slot (i : Fin s) (j : Fin k) : Fin A :=
  ⟨3*s+j.val*s+i.val,by
    have := G.spread
    have ht := Nat.mul_le_mul_right s (show j.val+1 ≤ k from j.isLt)
    rw [add_mul,one_mul] at ht
    omega⟩

def shared (i : Fin s) : Fin A :=
  ⟨if 0 < G.p.z+G.p.e then 3*s+k*s+i.val/2 else 0,by
    have := G.h.six
    split
    · rename_i h
      have := G.p.shared h
      omega
    omega⟩

def step (n x : ℕ) := if x+1 < n then x+1 else 0

def extra (i : Fin (A-2*s)) : Fin A :=
  ⟨3*s+step (k*s) i.val,by
    have := G.spread
    unfold step
    split
    · omega
    have := G.h.pos
    have := G.h.sparse
    omega⟩

def push (i : Fin (A-2*s)) := if i.val < k*s then G.p.x else 0

theorem slot_bounds (i : Fin s) (j : Fin k) :
    3*s ≤ (G.slot i j).val ∧ (G.slot i j).val < 3*s+k*s := by
  have ht := Nat.mul_le_mul_right s (show j.val+1 ≤ k from j.isLt)
  rw [add_mul,one_mul] at ht
  dsimp only [slot]
  omega

theorem slot_inj (i l : Fin s) (j n : Fin k) (he : G.slot i j = G.slot l n) :
    i=l ∧ j=n := by
  have hh := congrArg Fin.val he
  dsimp only [slot] at hh
  rcases lt_trichotomy j.val n.val with ht|ht|ht
  · have hu := Nat.mul_le_mul_right s (show j.val+1 ≤ n.val from ht)
    rw [add_mul,one_mul] at hu
    omega
  · rw [ht] at hh
    omega
  have hu := Nat.mul_le_mul_right s (show n.val+1 ≤ j.val from ht)
  rw [add_mul,one_mul] at hu
  omega

end Model

end RankCompetition.TR05.Jet.Cluster.MidEven
