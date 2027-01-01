import HpJet

namespace HiggsPower
variable {K : Type*} [Field K] [CharZero K]

theorem scalar (s : K) (hs : s^2 = 2) : 4+2*s ≠ 0 := by
  intro r
  have v : (2:K) = 0 := by linear_combination hs - (s-2)/2 * r
  norm_num at v

theorem unique (i s a b c d e : K)
    (h : Jet i s 0 0 0 a b c d e)
    (hi : i^2 = -1) (hs : s^2 = 2) :
    a=0 ∧ b=0 ∧ c=0 ∧ d=0 ∧ e=0 := by
  have w := resolve _ _ _ _ _ _ _ _ _ _ h hi hs
  have ns := scalar s hs
  have ha : a = 0 := by
    apply (mul_eq_zero.mp _).resolve_left ns
    linear_combination -w
  subst a
  obtain ⟨z,x,y,w',t⟩ := h
  have hc : c = 0 := by linear_combination z / 4
  subst c
  have hb : b = 0 := by
    apply (mul_eq_zero.mp _).resolve_left ns
    linear_combination -i*s/2*x - y + 4*t + 2*s*b*hi
  subst b
  exact ⟨rfl,rfl,rfl,by linear_combination x/4, by linear_combination t⟩

end HiggsPower
