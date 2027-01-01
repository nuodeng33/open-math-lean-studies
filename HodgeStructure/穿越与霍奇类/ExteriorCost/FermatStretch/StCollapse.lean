import Std.Tactic

namespace FermatStretch

theorem one_block (a b c d e : Nat)
    (n : 2 ≤ a+b+c+d+e)
    (h₁ : a+b+c+d+e ≤ 2*a+c+1)
    (h₂ : a+b+c+d+e ≤ 3*b+c+1)
    (h₃ : a+b+c+d+e ≤ 7*e+1)
    (h₄ : a+b+c+d+e ≤ b+5*d+1)
    (h₅ : a+b+c+d+e ≤ a+b+2*c+1) :
    a=3 ∧ b=2 ∧ c=1 ∧ d=1 ∧ e=1 := by
  have h : e≥1 := by omega
  have j : d≥1 := by omega
  omega

theorem separation (a b c d e : Nat)
    (n : 2 ≤ a+b+c+d+e)
    (exc : ¬(a=3 ∧ b=2 ∧ c=1 ∧ d=1 ∧ e=1)) :
    2*a+c+2 ≤ a+b+c+d+e ∨ 3*b+c+2 ≤ a+b+c+d+e ∨
    7*e+2 ≤ a+b+c+d+e ∨ b+5*d+2 ≤ a+b+c+d+e ∨
    a+b+2*c+2 ≤ a+b+c+d+e := by
  have := one_block a b c d e n
  omega

end FermatStretch
