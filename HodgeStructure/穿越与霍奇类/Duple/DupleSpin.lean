import DupleAssign
import Mathlib.Data.Nat.Choose.Basic

namespace Duple

def mult (i j : ℕ) := Nat.choose 2 i * Nat.choose 2 j

def slot (i : ℕ) (s : Bool) : ℤ :=
  if i=0 then -1 else if i=1 then (if s then 1 else -1) else 1

theorem two (s t : Bool) :
    out 1 1 s + out 3 1 t + value 1 = slot 1 s ∧
    out 1 2 s + out 3 2 t + value 2 = slot 1 t := by
  simpa [slot] using together s t

theorem levels (i : ℕ) (s : Bool) :
    slot i s = -1 ∨ slot i s = 1 := by
  unfold slot
  split_ifs <;> simp

def block (i : ℕ) := mult i 0 + mult i 1 + mult i 2

theorem count : (block 0 + block 1 + block 2 = 16) ∧
    8*(block 0 + block 1 + block 2) = 128 ∧
    8*mult 1 1=32 ∧
    8*(mult 0 0 + mult 0 2 + mult 2 0 + mult 2 2)=32 ∧
    8*(mult 0 1 + mult 1 0 + mult 1 2 + mult 2 1)=64 := by decide

theorem gain (m : ℕ) :
    Arrangement m m m m (-(m:ℤ)) (-(m:ℤ)) ∧
    ∀ t, feasible m m m t (-(m:ℤ)) (-(m:ℤ)) → t=m :=
  ⟨arrange ((diagonal m m).mpr rfl),fun t => (diagonal m t).mp⟩

theorem eitherEnd (n a b c : ℕ) (h : a+b+c=n) :
    a + 2*b ≤ n ∨ a + 2*c ≤ n := by omega

end Duple
