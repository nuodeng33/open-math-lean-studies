import HpUnique

namespace HiggsPower
variable {K : Type*} [Field K] [CharZero K]

def Quiet (i s p q r z : K) :=
    ∃ b c d e : K, Jet i s (p*z) (q*z^2) (r*z^3) 0 b c d e

omit [CharZero K] in
theorem signal (i s p q r z : K) (h : Quiet i s p q r z)
    (hi : i^2 = -1) (hs : s^2 = 2) :
    4*r*z^3 + 2*i*s*q*z^2 - 3*p*z = 0 := by
  obtain ⟨_,_,_,_,h⟩ := h
  linear_combination resolve _ _ _ _ _ _ _ _ _ _ h hi hs

theorem rotations (i s p q r : K) (a : Quiet i s p q r 1)
    (b : Quiet i s p q r (-1)) (c : Quiet i s p q r i)
    (hi : i^2 = -1) (hs : s^2 = 2) :
    p=0 ∧ q=0 ∧ r=0 := by
  have x := signal _ _ _ _ _ _ a hi hs
  have y := signal _ _ _ _ _ _ b hi hs
  have u := signal _ _ _ _ _ _ c hi hs
  have i0 : i ≠ 0 := by intro e; rw [e] at hi; norm_num at hi
  have s0 : s ≠ 0 := by intro e; rw [e] at hs; norm_num at hs
  have hq : q=0 := by
    apply (mul_eq_zero.mp _).resolve_left (mul_ne_zero i0 s0)
    linear_combination (x+y)/4
  subst q
  have w : 4*r+3*p=0 := by
    apply (mul_eq_zero.mp _).resolve_left i0
    linear_combination -u + 4*r*i*hi
  exact ⟨by linear_combination (w-x)/6,rfl,by linear_combination (w+x)/8⟩

end HiggsPower
