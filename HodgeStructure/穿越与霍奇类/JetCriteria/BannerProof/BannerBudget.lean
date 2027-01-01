namespace BannerBudget

theorem residual (n t d : Nat) (n3 : 3 ≤ n) (bound : d ≤ (n-2)*t) :
    d+t ≤ (n-1)*t := by
  rw [show n-1=n-2+1 by omega,Nat.add_mul,Nat.one_mul]
  omega

theorem joint (n t d c h : Nat) (n3 : 3 ≤ n) (bound : d ≤ (n-2)*t) :
    h+t+d+2*c ≤ (n-1)*(h+t+c) := by
  have := residual n t d n3 bound
  have a := Nat.mul_le_mul_right h (show 1 ≤ n-1 by omega)
  have b := Nat.mul_le_mul_right c (show 2 ≤ n-1 by omega)
  rw [Nat.one_mul] at a
  rw [Nat.mul_add,Nat.mul_add]
  omega

theorem combined (n t d c h s u twice : Nat)
    (n3 : 3 ≤ n) (bound : d ≤ (n-2)*t)
    (pairs : u ≤ 2*c+d)
    (slots : s ≤ h+t+u) (weight : twice=2*h+u+d+2*t) :
    max (2*s) twice ≤ 2*((n-1)*(h+t+c)) := by
  have := joint n t d c h n3 bound
  omega

theorem lower (n t d c h s u p : Nat)
    (n3 : 3 ≤ n) (bound : d ≤ (n-2)*t)
    (pairs : u ≤ 2*c+d)
    (slots : s ≤ h+t+u) (weight : 2*p=2*h+u+d+2*t) :
    max s p ≤ (n-1)*(h+t+c) := by
  have := combined n t d c h s u (2*p) n3 bound pairs slots weight
  omega

end BannerBudget