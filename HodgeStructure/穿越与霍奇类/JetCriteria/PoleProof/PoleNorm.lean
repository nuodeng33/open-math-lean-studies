import Mathlib.NumberTheory.SumFourSquares
import Mathlib.Tactic.Ring

namespace PoleNorm

theorem halve (x y : ℤ) (h : x%2=y%2) :
    ∃ z w : ℤ, x^2+y^2=2*z^2+2*w^2 := by
  let z := (x+y)/2
  let w := (x-y)/2
  have hx : x = z+w := by unfold z w; omega
  have hy : y = z-w := by unfold z w; omega
  exact ⟨z,w,by rw [hx,hy];ring⟩

theorem convert4 (a b c d : ℤ) :
    ∃ x y z w : ℤ, x^2+y^2+2*z^2+2*w^2 = a^2+b^2+c^2+d^2 := by
  have h : a%2=b%2 ∨ a%2=c%2 ∨ b%2=c%2 := by omega
  rcases h with h | h | h
  · obtain ⟨z,w,hz⟩ := halve a b h
    refine ⟨c,d,z,w,?_⟩
    rw [hz]
    ring
  · obtain ⟨z,w,hz⟩ := halve a c h
    refine ⟨b,d,z,w,?_⟩
    rw [show a^2+b^2+c^2+d^2 = (a^2+c^2)+b^2+d^2 by ring,hz]
    ring
  · obtain ⟨z,w,hz⟩ := halve b c h
    refine ⟨a,d,z,w,?_⟩
    rw [show a^2+b^2+c^2+d^2 = (b^2+c^2)+a^2+d^2 by ring,hz]
    ring

theorem norms (n : ℕ) (k : ℤ) (hk : k=1 ∨ k=2) :
    ∃ x y z w : ℤ, x^2+y^2+k*z^2+k*w^2 = n := by
  obtain ⟨a,b,c,d,h⟩ := Nat.sum_four_squares n
  have hc : (a:ℤ)^2+(b:ℤ)^2+(c:ℤ)^2+(d:ℤ)^2 = n := by exact_mod_cast h
  rcases hk with rfl | rfl
  · exact ⟨a,b,c,d,by simpa using hc⟩
  · obtain ⟨x,y,z,w,hz⟩ := convert4 a b c d
    exact ⟨x,y,z,w,hz.trans hc⟩

end PoleNorm
