import KumGram

namespace KumData.Orbit
open Finset
noncomputable section

theorem foldCast (f : Vec) : ((fold f : ℤ) : ℝ) = ∑ i, (f i : ℝ) := by
  rw [fold,viaSum,Int.cast_sum]

theorem ipCast (f g : Vec) :
    ((ip f g : ℤ) : ℝ) = ∑ i, (f i : ℝ) * g i := by
  unfold ip
  simp only [foldCast, Int.cast_mul]

def radius (a b c d : ℝ) :=
  25*a^2/9 + 25*b^2/4 + 225*c^2/4 + 450*d^2

def dual (l : Lab) (b c d : ℝ) (i : Pt) :=
  5*b/8 + 15*c/8*med l i + 15*d/4*fine l i

theorem coords (l : Lab) (b c d : ℝ) (i : Pt) :
    dual l b c d i ^ 2 =
    25*b^2/64 + (75*b*c/32) * (med l i:ℝ) + (75*b*d/16) * (fine l i:ℝ) +
    (225*c^2/64) * ((med l i:ℝ) * med l i) +
    (225*d^2/16) * ((fine l i:ℝ) * fine l i) +
    (225*c*d/16) * ((med l i:ℝ) * fine l i) := by
  unfold dual
  ring

theorem length (l : Lab) (a b c d : ℝ) :
    (5*a/3)^2 + (∑ i, dual l b c d i ^ 2) = radius a b c d := by
  obtain ⟨e,f,g,h,r⟩ := sizes l
  simp only [coords, sum_add_distrib, ← mul_sum, ← ipCast, ← foldCast, e, f, g, h, r,
    sum_const, card_univ, Fintype.card_fin]
  norm_num [radius]
  ring

end
end KumData.Orbit
