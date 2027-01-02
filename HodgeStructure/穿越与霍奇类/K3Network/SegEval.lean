import SegDiv

namespace KSSegre
variable {R : Type} [CommRing R]

def cOne (X Y k u : R) (m : ℕ) :=
  (mulPow (1+k*u) (bracket X Y u) m).1
def cTwo (X Y k u : R) (m : ℕ) :=
  (mulPow (1+k*u) (bracket X Y u) m).2
def reader (X Y k c u i : R) (m : ℕ) :=
  i*cTwo X Y k u m + cOne X Y k u m*c*(X*Y)^(m+1)*u^m

theorem normClear (c l d j B g h i U : R) (hi : i^2 = -1)
    (hn : g^2 - j*h^2 = d^2*U^2) (hr : c*l*g = i*U) :
    g^2*(1+c^2*((l*d)^2-2*l*j*B*h-j*B^2*U^2)) =
    -j*(i*h+g*c*B*U)^2 := by
  linear_combination hn + (j*h^2 + d^2*U^2)*hi +
     ((c*l*g+i*U)*d^2 - 2*g*c*j*B*h)*hr

theorem onPair (X Y D k l c u i : R) (m : ℕ)
    (hi : i^2 = -1) (hX : X = D+k) (hY : Y = D-k)
    (hr : c*l*cOne X Y k u m = i*u^m) :
    (cOne X Y k u m)^2*(1+base X Y D k l c (X*Y*u) m) =
      -bracket X Y u*(reader X Y k c u i m)^2 := by
  rw [specializeBase]
  exact normClear _ _ _ _ _ _ _ _ _ hi (powers X Y D k u hX hY m) hr


def first (X Y u a : R) := 1+(X-a-Y)*u
def firstRoot (X Y k c u i : R) (m : ℕ) :=
  -i*bracket X Y u*reader X Y k c u i m

theorem firstValue (X Y D k l c u i : R) (m : ℕ)
    (hi : i^2 = -1) (hX : X = D+k) (hY : Y = D-k)
    (hr : c*l*cOne X Y k u m = i*u^m) :
    (firstRoot X Y k c u i m)^2 =
      (cOne X Y k u m)^2*(1+base X Y D k l c (X*Y*u) m)*bracket X Y u := by
  unfold firstRoot
  rw [onPair X Y D k l c u i m hi hX hY hr, mul_pow, mul_pow, neg_sq, hi]
  ring

theorem correction (X Y D k l c u i a : R) (m : ℕ)
    (hi : i^2 = -1) (hX : X = D+k) (hY : Y = D-k)
    (hr : c*l*cOne X Y k u m = i*u^m) :
    ∃ r : R, (firstRoot X Y k c u i m)^2 =
      (cOne X Y k u m)^2*(1+base X Y D k l c a m)*first X Y u a +
         (a-X*Y*u)*r := by
  obtain ⟨d,hd⟩ := clears X Y D k l c a (X*Y*u) m
  refine ⟨(cOne X Y k u m)^2 *
    ((1+base X Y D k l c a m)*u-d*bracket X Y u), ?_⟩
  rw [firstValue X Y D k l c u i m hi hX hY hr]
  have ht : bracket X Y u - first X Y u a = (a-X*Y*u)*u := by
    unfold bracket first
    ring
  linear_combination (cOne X Y k u m)^2*
    ((1+base X Y D k l c a m)*ht-bracket X Y u*hd)

end KSSegre
