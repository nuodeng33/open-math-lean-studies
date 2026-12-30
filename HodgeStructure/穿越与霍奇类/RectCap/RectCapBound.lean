import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Ring

namespace RectCap

def balance (a b t r q : ℕ) := r ≤ t*q/a + t*q/b

def feasible (a b t r q : ℕ) :=
  ∃ x y : ℕ, x+y=r ∧ a*x≤t*q ∧ b*y≤t*q

theorem cut {a b t r q : ℕ} (ha : 0<a) (hb : 0<b) :
    feasible a b t r q ↔ balance a b t r q := by
  unfold balance
  constructor
  · rintro ⟨x,y,w,e,f⟩
    rw [←w]
    exact Nat.add_le_add ((Nat.le_div_iff_mul_le ha).mpr (by rwa [Nat.mul_comm]))
      ((Nat.le_div_iff_mul_le hb).mpr (by rwa [Nat.mul_comm]))
  · intro w
    let x := min r (t*q/a)
    refine ⟨x,r-x,by unfold x;omega,?_,?_⟩
    · rw [Nat.mul_comm]
      exact (Nat.le_div_iff_mul_le ha).mp (min_le_right _ _)
    · rw [Nat.mul_comm]
      exact (Nat.le_div_iff_mul_le hb).mp (by
        unfold x
        by_cases k : r ≤ t*q/a
        · rw [min_eq_left k,Nat.sub_self]
          exact Nat.zero_le _
        · rw [min_eq_right (Nat.le_of_lt (Nat.lt_of_not_ge k))]
          exact Nat.sub_le_iff_le_add.mpr (by rw [Nat.add_comm]; exact w))

theorem boxes (a t x q : ℕ) :
    (a+t)*x ≤ t*(x+q) ↔ a*x≤t*q := by
  rw [Nat.add_mul,Nat.mul_add]
  omega

theorem pack {a b t r q : ℕ} (ha : 0<a) (hb : 0<b)
    (h : balance a b t r q) :
    ∃ x y : ℕ, x+y=r ∧ (a+t)*x≤t*(x+q) ∧ (b+t)*y≤t*(y+q) ∧ (x+q)+(y+q)=r+2*q := by
  obtain ⟨x,y,w,u,v⟩ := (cut ha hb).mpr h
  exact ⟨x,y,w,(boxes _ _ _ _).mpr u,(boxes _ _ _ _).mpr v,by omega⟩

theorem limit {a b t r q : ℕ} (ha : 0<a) (hb : 0<b)
    (w : balance a b t r q) : a*b*r ≤ (a+b)*t*q := by
  obtain ⟨x,y,s,u,v⟩ := (cut ha hb).mpr w
  rw [←s]
  calc
    _ = b*(a*x) + a*(b*y) := by ring
    _ ≤ b*(t*q) + a*(t*q) := Nat.add_le_add (Nat.mul_le_mul_left b u) (Nat.mul_le_mul_left a v)
    _ = _ := by ring

end RectCap
