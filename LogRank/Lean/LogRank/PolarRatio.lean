module

public import LogRank.PolarProduct

/-! A bounded ratio between the retained row fraction and the missed column fraction gives uniform progress. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Polar

open Finset Matrix LogRankConjecture Relay
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}

variable {f : X → Y → Bool} {x y a b u v s t : ℝ}
  {R : Finset X} {C : Finset Y}

def Ready (u x y : ℝ) := 2*u*y+u*(1-u)/4 ≤ (1-u)*(x-y)

theorem controlled (hu : 0 < u) (hx : x ≤ 1) (hg : u ≤ x-y) :
    y ≤ (1-u)*x := by
  linarith only [hg,mul_le_mul_of_nonneg_left hx hu.le]

theorem first (hu : 0 < u) (hw : u ≤ 1) (hx : x ≤ 1/3) (hg : u ≤ x-y) :
    Ready u x y := by
  have hy := (controlled hu (show x ≤ 1 by linarith) hg).trans
    (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hw))
  unfold Ready
  linarith only [mul_le_mul_of_nonneg_left hy hu.le, mul_le_mul_of_nonneg_left hg
    (sub_nonneg.mpr hw),mul_nonneg hu.le (sub_nonneg.mpr hw)]

theorem product (hu : 0 < u) (hw : u ≤ 1) (hx : x ≤ 1) (hx' : 1/3 ≤ x)
    (hb : 0 ≤ b) (hg : u ≤ x-y) (hh : u ≤ a-b) (s : ℝ) (hs : 2*x*b+s ≤ x+b) :
    2*u*(y*b)+u*(1-u)*s ≤ (1-u)*(x*a-y*b) := by
  have hc : u*(x+b) ≤ x*a-y*b := by
    linarith only [mul_le_mul_of_nonneg_left hg hb,mul_le_mul_of_nonneg_left hh
      (show 0 ≤ x by linarith)]
  linarith only [mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr hw),
    mul_le_mul_of_nonneg_left hs (mul_nonneg hu.le (sub_nonneg.mpr hw)),
    mul_le_mul_of_nonneg_right (controlled hu hx hg) (mul_nonneg hu.le hb)]

theorem second (hu : 0 < u) (hw : u ≤ 1) (hx : x ≤ 1) (hx' : 1/3 ≤ x)
    (hb : 0 ≤ b) (hb' : b ≤ 3/4) (hg : u ≤ x-y) (hh : u ≤ a-b) :
    Ready u (x*a) (y*b) := by
  have hh' : 2*x*b+1/4 ≤ x+b := by
    linarith only [mul_nonneg (show 0 ≤ x-1/4 by linarith) (show 0 ≤ 1-4*b/3 by linarith),
      mul_nonneg hb (sub_nonneg.mpr hx)]
  unfold Ready
  linarith only [product hu hw hx hx' hb hg hh (1/4) hh']

end LogRank.Polar
