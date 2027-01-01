import BlockTraceIndex
import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.Group.Action.Defs

namespace BlockTrace
variable {V : Type*} [AddCommGroup V]

def transfer (k : ℕ) (P : ℕ → V) (j : ℕ) : V := k • P (k*j)

def shift (i : ℕ) (P : ℕ → V) (j : ℕ) : V := if i ≤ j then P (j-i) else 0

def constantPart (x : V) (j : ℕ) : V := if j = 0 then x else 0

theorem shifted_index {k : ℕ} (hk : 2 ≤ k) (P : ℕ → V) (j : ℕ) :
    transfer k (shift (k-1) P) (j+1) = k • P (k*j+1) := by
  have b := shifted (j:=j) (k:=k) (by omega)
  simp only [transfer,shift,ite_eq_left (show k-1 ≤ k*(j+1) by omega),
    show k*(j+1)-(k-1)=k*j+1 by omega]

theorem zero_slot {k : ℕ} (hk : 2 ≤ k) (P : ℕ → V) :
    transfer k (shift (k-1) P) 0 = 0 := by
  simp [shift,transfer,show k-1 ≠ 0 by omega]

theorem disappear {k i : ℕ} (hi : 0<i) (hik : i<k) (x : V) (j : ℕ) :
    transfer k (shift i (constantPart x)) j = 0 := by
  rcases j with _|j
  · simp [transfer,shift,hi.ne']
  · have h : i < k*(j+1) := by rw [Nat.mul_succ]; omega
    simp [transfer,shift,h.le,constantPart,show k * (j+1) - i ≠ 0 by omega]

theorem baseline {a b : ℕ} (ha : 2≤a) (hb : 2≤b) (x : V) (j : ℕ) :
    transfer (a*b) (shift b (constantPart x)) j +
        transfer (a*b) (shift ((a-1)*b+1) (constantPart x)) j = 0 := by
  obtain ⟨p,q,r,s,_⟩ := first_match ha hb
  rw [disappear p q,disappear r s,add_zero]

theorem recover {a b m : ℕ} (ha : 2≤a) (hb : 2≤b) (x : V)
    (P v : ℕ → V) (hP : ∀ j, j+1<m → (a*b) • P (a*b*j+1) = v (j+1)) (hv : v 0=0)
    (j : ℕ) (hj : j<m) :
    transfer (a*b) (shift b (constantPart x)) j +
      transfer (a*b) (shift ((a-1)*b+1) (constantPart x)) j +
      transfer (a*b) (shift ((a-1)*b+1+(b-2)) P) j = v j := by
  have h : 2 ≤ a*b := by nlinarith
  rw [baseline ha hb,zero_add,(first_match ha hb).2.2.2.2]
  cases j with
  | zero => exact (zero_slot h P).trans hv.symm
  | succ j => exact (shifted_index h P j).trans (hP j hj)

end BlockTrace
