/-! Central corrections and the last symplectic shear from the separation argument. -/
namespace PrymLie

section
variable {W R : Type} [Lean.Grind.AddCommGroup R]

theorem correction (shift : R → W → W) (d : W → R) (s c : W → W)
    (zero : ∀ x, shift 0 x = x)
    (add : ∀ t u x, shift t (shift u x) = shift (t+u) x)
    (fix : ∀ t x, s (shift t x)=shift t (s x))
    (odd : ∀ x, d (s x) = -(d x))
    (center : ∀ t x, d (shift t x)=d x)
    (move : ∀ x, c x=shift (d x) x) (x : W) :
    c (s (c x)) = s x := by
  rw [move x, fix, move, center, add, odd]
  have h : -d x + d x = 0 := Lean.Grind.AddCommGroup.neg_add_cancel _
  rw [h, zero]

theorem correction_inverse (shift : R → W → W) (d : W → R) (s t c : W → W)
    (zero : ∀ x, shift 0 x = x)
    (add : ∀ z u x, shift z (shift u x) = shift (z+u) x)
    (fix : ∀ z x, s (shift z x)=shift z (s x))
    (odd : ∀ x, d (s x) = -(d x))
    (center : ∀ z x, d (shift z x)=d x)
    (move : ∀ x, c x=shift (d x) x)
    (inv : ∀ x, t (s x)=x) (x : W) : t (c (s (c x)))=x := by
  rw [correction shift d s c zero add fix odd center move, inv]

end

section
variable {R : Type} [Lean.Grind.CommRing R]

def pairing (x y z w X Y Z W : R) := x*Y-y*X+z*W-w*Z

theorem two_shears (b c x y z w X Y Z W : R) :
    pairing (x+c*z) y z (w+b*c*z-c*y) (X+c*Z) Y Z (W+b*c*Z-c*Y)
      = pairing x y z w X Y Z W := by
  unfold pairing
  grind

theorem requested_shear (b c : R) :
    (0:R)+c*1=c ∧ 0+b*c*1-c*b=0 := by grind

theorem nearby (a b j s u : R) (ha : j*b=a) (hz : a*j=0) :
    u + j*(s+u*b) = (1+a)*(u+j*s) := by grind

end
end PrymLie
