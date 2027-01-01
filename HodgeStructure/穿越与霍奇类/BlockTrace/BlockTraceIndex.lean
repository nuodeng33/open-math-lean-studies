import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Data.Nat.ModEq

namespace BlockTrace

def weight (b h : ℕ) (k : ℕ × ℕ) := b * k.1 + (h*b+1) * k.2

theorem express (b h : ℕ) (k : ℕ × ℕ) :
    weight b h k = k.2 + b*(k.1+h*k.2) := by
  unfold weight
  ring

theorem residue {b : ℕ} (h : ℕ) {k : ℕ × ℕ} (hk : k.2 < b) :
    weight b h k % b = k.2 := by
  rw [express, Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hk]

theorem no_collision {b h : ℕ} {k l : ℕ × ℕ}
    (hk : k.2 < b) (hl : l.2 < b) (e : weight b h k = weight b h l) : k = l := by
  have a : k.2 = l.2 := by rw [← residue h hk, ← residue h hl,e]
  rw [weight,weight,a] at e
  exact Prod.ext (Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_right_cancel e)) a

theorem boundary_collision (b h : ℕ) :
    weight b h (h*b+1,0) = weight b h (0,b) := by
  simp [weight, Nat.mul_comm]

theorem enough {b d m k j : ℕ} (test : d*(m-1)<b) (hd : k≤d) (hj : j≤k*(m-1)) :
    j<b := lt_of_le_of_lt (le_trans hj (Nat.mul_le_mul_right _ hd)) test

theorem first_match {a b : ℕ} (ha : 2≤a) (hb : 2≤b) :
    0 < b ∧ b < a*b ∧ 0 < (a-1)*b+1 ∧ (a-1)*b+1 < a*b ∧
      (a-1)*b+1 + (b-2) = a*b-1 := by
  have h := Nat.sub_add_cancel (show 1 ≤ a by omega)
  have g : (a-1)*b+b = a*b := by rw [← Nat.succ_mul, Nat.succ_eq_add_one,h]
  exact ⟨by omega, by nlinarith, by omega, by omega, by omega⟩

theorem shifted {k j : ℕ} (h : 1 ≤ k) :
    k-1+(k*j+1) = k*(j+1) := by rw [Nat.mul_succ]; omega

theorem slot {k m j : ℕ} (h : 1 ≤ k) (hj : j+1<m) :
    k*j + 1 < k*m := by
  have a := Nat.mul_le_mul_left k (show j+2 ≤ m by omega)
  rw [Nat.mul_add] at a
  omega

end BlockTrace
