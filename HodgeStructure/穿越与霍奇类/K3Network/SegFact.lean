import SegEval

namespace KSSegre
variable {R : Type} [CommRing R]

theorem factorProduct (D l c j g h v u B : R) (m : ℕ)
    (hv : v^2 = j) (hn : g^2-j*h^2=(D^m)^2*(u^m)^2) :
    c^2*((l*D^m)^2 - 2*l*j*B*h - j*B^2*(u^m)^2) * (u^m)^2 =
      c^2*((l*(g+v*h)+v*B*(u^m)^2)*(l*(g-v*h)-v*B*(u^m)^2)) := by
  rw [← hv] at hn ⊢
  linear_combination -(c^2*l^2)*hn

theorem lifted (X Y D k c l u v : R) (m : ℕ) (hX : X=D+k) (hY : Y=D-k)
    (hv : v^2 = bracket X Y u) :
    base X Y D k l c (X*Y*u) m * (u^m)^2 =
      c^2*((l*(1+k*u+v)^m+v*(X*Y)^(m+1)*(u^m)^2)*
           (l*(1+k*u-v)^m-v*(X*Y)^(m+1)*(u^m)^2)) := by
  have hp := evaluate (1+k*u) _ v hv m
  have hm := evaluate (1+k*u) _ (-v) (show (-v)^2=bracket X Y u by rw [neg_sq,hv]) m
  rw [neg_mul, ← sub_eq_add_neg, ← sub_eq_add_neg] at hm
  rw [specializeBase]
  have hh := factorProduct D l c _ _ _ v u ((X*Y)^(m+1)) m hv (powers X Y D k u hX hY m)
  rw [hp,hm] at hh
  exact hh


theorem slide (a b p l r t u R₀ : R) (m : ℕ)
    (h : r*a=u*p*b) (ht : t=R₀*((a*b)^m)*u^m) :
    a^m*(l*r^m+t) = b^m*u^m*(l*p^m+R₀*(a^m)^2) := by
  have he := congrArg (fun z : R => z^m) h
  simp only [mul_pow] at he
  rw [ht, mul_pow a b m]
  linear_combination l*he

theorem splitFactors (X Y D k c l u v a b p q W : R)
    (m : ℕ) (hX : X=D+k) (hY : Y=D-k)
    (hv : v^2 = bracket X Y u) (ha : X*Y*u = a*b)
    (hw : v*(X*Y) = -W)
    (hp : (1+k*u+v)*a = u*p*b)
    (hq : (1+k*u-v)*b = u*q*a) :
    ((a^m)*(b^m)*(u^m)^2)*base X Y D k l c (a*b) m =
    ((a^m)*(b^m)*(u^m)^2)*
      (c^2*((l*p^m-W*(a^m)^2)*(l*q^m+W*(b^m)^2))) := by
  have ht : v*(X*Y)^(m+1)*(u^m)^2 = -W*(a*b)^m*u^m := by
    rw [← hw, ← ha, mul_pow (X*Y) u m, pow_succ (X*Y) m]
    ring
  have hp' := slide a b p l _ _ u (-W) m hp ht
  rw [neg_mul W,← sub_eq_add_neg] at hp'
  have hq' := slide b a q l _ (-(v*(X*Y)^(m+1)*(u^m)^2)) u W m hq (by
    rw [ht,mul_comm b a]
    ring)
  rw [← sub_eq_add_neg] at hq'
  have hL := lifted X Y D k c l u v m hX hY hv
  rw [ha] at hL
  have hcombo := congrArg₂ (fun i j : R => c^2*i*j) hp' hq'
  linear_combination (a^m*b^m)*hL + hcombo

end KSSegre
