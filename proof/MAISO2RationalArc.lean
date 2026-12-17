module

public import MAISO2ContactFit

@[expose] public section

/-! A single bounded rational arc for Theorem 3's second positive
regret phase, avoiding the gluing of local smooth envelopes. -/
open Set MeasureTheory Filter
open scoped BigOperators Classical Topology
namespace MAIS.O2.Scalar
noncomputable section
open MAIS.O2.Radius MAIS.O2.Sparse

variable {x y t a c δ B : ℝ}


variable {u z : ℝ}

def arc (u z : ℝ) :=
  u*(1+u)*z/(z^2+u) + (u^2/64)*z*(z^2-u^2)^2/(z^2+u)^3

theorem arc_odd (u z : ℝ) : arc u (-z) = -arc u z := by
  simp only [arc,neg_sq];ring

theorem arc_smooth (hu : 0 < u) : ContDiff ℝ 2 (arc u) := by
  unfold arc
  fun_prop (disch:=intro x; positivity)

theorem arc_bounded (hu : 0 < u) (hu' : u ≤ 1/3) (z : ℝ) : |arc u z| ≤ 5/12 := by
  have hd : 0 < z^2+u := by positivity
  have he : 10*u*|z| ≤ 3*(z^2+u) := by
    have h := sq_nonneg (3*|z|-5*u)
    nlinarith [sq_abs z]
  have hm : |z^2-u^2| ≤ z^2+u := by
    rw [abs_le];constructor <;> nlinarith [sq_nonneg z]
  have ha : |u*(1+u)*z/(z^2+u)| ≤ 2/5 := by
    rw [abs_div,abs_of_pos hd,abs_mul,abs_of_pos (by positivity : 0 < u*(1+u)),div_le_iff₀ hd]
    linarith only [he,mul_le_mul_of_nonneg_right hu' (show 0 ≤ u*|z| by positivity)]
  have hb : |(u^2/64)*z*(z^2-u^2)^2/(z^2+u)^3| ≤ 1/64 := by
    rw [abs_div,abs_of_pos (pow_pos hd 3),abs_mul,abs_mul,
      abs_of_pos (by positivity : 0 < u^2/64),abs_of_nonneg (sq_nonneg (z^2-u^2)),div_le_iff₀ (pow_pos hd 3)]
    have hk := pow_le_pow_left₀ (abs_nonneg _) hm 2
    rw [sq_abs] at hk
    have h1 : u^2*|z| ≤ z^2+u := by
      linarith only [he,mul_le_mul_of_nonneg_right hu' (show 0 ≤ u*|z| by positivity),hd]
    linarith only [mul_le_mul h1 hk (sq_nonneg _) hd.le]
  unfold arc
  apply le_trans (abs_add_le _ _)
  linarith

theorem arc_ceiling (hu : 0 < u) (hu' : u ≤ 1/3) (hz : z ∈ Icc (0:ℝ) 1) :
    (1+z)*arc u z + (u/4)*(z-u)^2 ≤ z+u^2 := by
  have hx := hz.1
  have hy := hz.2
  have hd : 0 < z^2+u := by positivity
  have hd' : z^2+u ≤ 2 := by nlinarith
  have h1 : (z+u)/(z^2+u) ≥ u/2 := (le_div_iff₀ hd).mpr
    (by linarith [mul_le_mul_of_nonneg_left hd' hu.le])
  have h2 : (u^2/64)*z*(1+z)*(z+u)/(z^2+u)^2 ≤ 1/2 := by
    apply (div_le_iff₀ (pow_pos hd 2)).mpr
    have hk : z*(1+z)*(z+u) ≤ 1*2*2 := mul_le_mul
      (mul_le_mul hy (by linarith) (by positivity) zero_le_one) (by linarith) (by positivity)
      (by positivity)
    linarith only [mul_le_mul_of_nonneg_left hk (sq_nonneg u),pow_le_pow_left₀ hu.le
      (show u ≤ z^2+u from le_add_of_nonneg_left (sq_nonneg _)) 2,sq_nonneg u]
  have he : z+u^2-(1+z)*arc u z =
      (z-u)^2*((z+u)/(z^2+u))*(1-(u^2/64)*z*(1+z)*(z+u)/(z^2+u)^2) := by
    unfold arc
    field_simp;ring
  have h3 := mul_le_mul (mul_le_mul_of_nonneg_left h1 (sq_nonneg (z-u)))
    (show 1/2 ≤ 1-(u^2/64)*z*(1+z)*(z+u)/(z^2+u)^2 by linarith) (by norm_num) (by positivity)
  linarith only [h3,he]

#print axioms arc_ceiling
#print axioms arc_bounded

theorem arc_inner (hu : 0 < u) (hu' : u ≤ 1/3) (hz : z ∈ Icc (0:ℝ) u) :
    z-u^2 + (u^2/2)*(z-u)^2 ≤ (1-z)*arc u z := by
  have hx := hz.1
  have hy := hz.2
  have hd : 0 < z^2+u := by positivity
  have hd' : z^2+u ≤ 2 := by nlinarith
  have h1 : u^2/2 ≤ (z+u)^2/(z^2+u) := (le_div_iff₀ hd).mpr (by
    linarith [mul_le_mul_of_nonneg_left hd' (sq_nonneg u),
      pow_le_pow_left₀ hu.le (show u ≤ z+u from le_add_of_nonneg_left hx) 2])
  have h2 : (z-u)^2 ≤ u-z := by nlinarith
  have h3 := mul_le_mul h1 h2 (sq_nonneg _) (by positivity)
  have he : (1-z)*arc u z-(z-u^2) =
      (z+u)^2/(z^2+u)*(u-z)+(1-z)*((u^2/64)*z*(z^2-u^2)^2/(z^2+u)^3) := by
    unfold arc
    field_simp;ring
  have h4 : 0 ≤ (1-z)*((u^2/64)*z*(z^2-u^2)^2/(z^2+u)^3) :=
    mul_nonneg (by linarith) (by positivity)
  linarith only [h3,he,h4]

theorem arc_outer (hu : 0 < u) (hu' : u ≤ 1/3) (hz : z ∈ Icc u 1) :
    u+(u^5/512)*(z-u)^2 ≤ arc u z := by
  have hx := hz.1
  have hy := hz.2
  have hp := hu.trans_le hx
  have hd : 0 < z^2+u := by positivity
  have hd' : z^2+u ≤ 2 := by nlinarith
  have h1 : u^5/512 ≤ (u^2/64)*z*(z+u)^2/(z^2+u)^3 := by
    apply (le_div_iff₀ (pow_pos hd 3)).mpr
    have h2 := mul_le_mul hx (pow_le_pow_left₀ hu.le
      (show u ≤ z+u from le_add_of_nonneg_left hp.le) 2) (sq_nonneg _) hp.le
    linarith only [mul_le_mul_of_nonneg_left h2 (sq_nonneg u),
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le hd' 3)
        (show 0 ≤ u^5 from by positivity)]
  have he : arc u z - u =
      u*(z-u)*(1-z)/(z^2+u) + ((u^2/64)*z*(z+u)^2/(z^2+u)^3)*(z-u)^2 := by
    unfold arc
    field_simp;ring
  have h2 := div_nonneg (mul_nonneg (mul_nonneg hu.le (sub_nonneg.mpr hx))
    (sub_nonneg.mpr hy)) hd.le
  linarith only [he,h2,mul_le_mul_of_nonneg_right h1 (sq_nonneg (z-u))]

#print axioms arc_inner
#print axioms arc_outer

end
end MAIS.O2.Scalar
