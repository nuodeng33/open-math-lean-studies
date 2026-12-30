import RoutesStart

namespace Routes

variable {V : Type*} {M : Room V} {j a h e d : ℕ} {x y : Row V}

def tail (a e : ℕ) : ℤ := if e ≤ a then 1 else f (e-a)-2

def beta (a e : ℕ) : ℤ := f (a - min e a) * tail a e

theorem tail_unit (a e : ℕ) : ¬ (5:ℤ) ∣ tail a e := by
  unfold tail
  split
  · decide
  · have g := f1 (by omega : 1 ≤ e-a)
    intro h
    have b := dvd_sub g h
    rw [sub_sub_cancel] at b
    exact (by decide : ¬(5:ℤ) ∣ 2) b

theorem lift_beta (a e : ℕ) :
    f a * tail a e = f (min e a) * beta a e := by
  unfold beta
  rw [←mul_assoc,←f_sum, Nat.add_sub_of_le (min_le_right e a)]

theorem take_two (a e : ℕ) : ∃ z : ℤ, beta a e = 2*z+1 := by
  unfold beta tail
  split
  · obtain ⟨z,g⟩ := odd (a - min e a)
    exact ⟨z,by rw [mul_one,g]⟩
  · obtain ⟨z,g⟩ := odd (e-a)
    have h : a - min e a = 0 := by omega
    exact ⟨z-1,by rw [h,show f 0 = 1 by decide,g]; ring⟩

end Routes
