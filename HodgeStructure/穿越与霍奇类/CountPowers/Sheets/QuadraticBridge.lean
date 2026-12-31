import CubeParity

namespace Sheets

def digit (a b : ℤ) : ℤ := (1+a)*b

theorem exchange (x y z : ℤ) :
    digit x z + digit (-x) (z*y) = digit y z + digit (-y) (z*x) := by
  unfold digit
  ring

theorem repair (x y z t : ℤ) :
    (digit x z + digit (-x) (z*y)) + (digit x t + digit (-x) t)
       = (digit x z + digit (-x) t) + (digit x t + digit (-x) (z*y)) := by
  unfold digit
  ring

theorem tradeThird (x y z t : ℤ) :
    (digit y z + digit (-y) (z*x)) + (digit x t + digit (-x) t)
       = (digit x z + digit (-x) t) + (digit x t + digit (-x) (z*y)) := by
  rw [← exchange x y z,repair]

theorem elliptic (x z m n : ℤ) (h : (m+n)%2=0) :
    m*digit x z + n*digit (-x) z =
      2*(((m+n)/2)*z + ((m-n)/2)*(z*x)) := by
  have hp : m+n=2*((m+n)/2) := by omega
  have hm : m-n=2*((m-n)/2) := by omega
  unfold digit
  calc
    _ = (m+n)*z + (m-n)*(z*x) := by ring
    _ = _ := by
      conv_lhs => rw [hp,hm]
      ring

theorem modThree : ∀ a : Fin 3, a.val^2%3 ≠ 2 := by decide +kernel
theorem modFive : ∀ a : Fin 5, a.val^2%5 ≠ 2 ∧ a.val^2%5 ≠ 3 := by decide +kernel

theorem normObstruction (x y : ℕ) (p d : ℕ)
    (which : (p=3 ∧ d=2) ∨ (p=5 ∧ (d=2 ∨ d=3)))
    (h : (x*x)%p = (d*y*y)%p) :
    p ∣ x ∧ p ∣ y := by
  have hp : p > 0 := by omega
  have hx := Nat.mod_lt x hp
  have hy := Nat.mod_lt y hp
  have q : (x%p*(x%p))%p = (d*(y%p)*(y%p))%p := by
    simpa only [Nat.mul_mod,Nat.mod_mod] using h
  rw [Nat.dvd_iff_mod_eq_zero,Nat.dvd_iff_mod_eq_zero]
  rcases which with ⟨rfl,rfl⟩ | ⟨rfl,h'⟩
  · have t : ∀ a b : Fin 3, a.val*a.val % 3 = (2*b.val*b.val)%3 → a.val=0 ∧ b.val=0 := by decide +kernel
    exact t ⟨_,hx⟩ ⟨_,hy⟩ q
  · have t : ∀ a b : Fin 5, (a.val*a.val % 5 = (2*b.val*b.val)%5 ∨
        a.val*a.val % 5 = (3*b.val*b.val)%5) → a.val=0 ∧ b.val=0 := by decide +kernel
    apply t ⟨_,hx⟩ ⟨_,hy⟩
    rcases h' with rfl|rfl
    · exact Or.inl q
    · exact Or.inr q

end Sheets
