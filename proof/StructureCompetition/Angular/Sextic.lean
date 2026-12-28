module

public import StructureCompetition.Angular.CoordinateForms

/-! The explicit degree-six map, including its coordinate formulas, quarter-turn symmetry and regularity. -/

@[expose] public section

namespace StructureCompetition.Angular
open Filter Topology Set
noncomputable section

open Real

def sixReal (x y : ℝ) := y^6+10*x*y^5-2*x^2*y^4-2*x^4*y^2-10*x^5*y+x^6

def sixImag (x y : ℝ) := x^2*y^2*(x^2-y^2)

def sextic (η : ℝ) (z : ℂ) : ℂ :=
  ↑(sixReal z.re z.im)+↑(η*sixImag z.re z.im)*Complex.I

theorem sextic_real (η : ℝ) (z : ℂ) : (sextic η z).re=sixReal z.re z.im := by
  simp [sextic]

theorem sextic_imag (η : ℝ) (z : ℂ) : (sextic η z).im=η*sixImag z.re z.im := by
  simp [sextic]

theorem sextic_planar (η : ℝ) : Planar 6 (sextic η) := by
  have h (j : ℕ) (a : ℂ) (hj : j≤6) := Planar.at_column 6 a hj
  have he := (((((h 6 1 (by decide)).add (h 5 10 (by decide))).add
    (h 4 (-2-η*Complex.I) (by decide))).add
    (h 2 (-2+η*Complex.I) (by decide))).add
    (h 1 (-10) (by decide))).add (h 0 1 (by decide))
  convert he using 1
  funext z
  norm_num [sextic,sixReal,sixImag]
  ring

theorem sextic_ne {η : ℝ} (hη : 0<η) {z : ℂ} (hz : z≠0) :
    sextic η z≠0 := by
  intro he
  have hi := sextic_imag η z
  have hr := sextic_real η z
  rw [he,Complex.zero_im,eq_comm,mul_eq_zero,or_iff_right hη.ne',sixImag,
    mul_eq_zero,mul_eq_zero,sub_eq_zero,sq_eq_sq_iff_eq_or_eq_neg] at hi
  rw [he,Complex.zero_re,sixReal] at hr
  rcases hi with (hx|hy)|(h|h)
  · have hx' := sq_eq_zero_iff.mp hx
    have hy : z.im≠0 := fun hy => hz (Complex.ext hx' hy)
    simp [hx'] at hr
    exact pow_ne_zero 6 hy hr.symm
  · have hy' := sq_eq_zero_iff.mp hy
    have hx : z.re≠0 := fun hx => hz (Complex.ext hx hy')
    simp [hy'] at hr
    exact pow_ne_zero 6 hx hr.symm
  · have hn : z.im≠0 := fun hy => hz (Complex.ext (h.trans hy) hy)
    rw [h] at hr
    exact (mul_ne_zero (show (-2:ℝ)≠0 by norm_num) (pow_ne_zero 6 hn))
      (by linarith only [hr])
  have hn : z.im≠0 := fun hy => hz (Complex.ext (by rw [h,hy,neg_zero,Complex.zero_re]) hy)
  rw [h] at hr
  exact (mul_ne_zero (show (-2:ℝ)≠0 by norm_num) (pow_ne_zero 6 hn)) (by linarith only [hr])

theorem sextic_regular {η : ℝ} (hη : 0<η) : RegularRays (sextic η) :=
  fun t => sextic_ne hη (ray_ne t)

theorem sextic_proper {η : ℝ} (hη : 0<η) : IsProperMap (sextic η) :=
  ((sextic_planar η).proper_iff (by decide)).mpr (sextic_regular hη)

open scoped ComplexConjugate in
theorem sextic_symmetry (η t : ℝ) : sextic η (ray (t+π/2))=conj (sextic η (ray t)) := by
  apply Complex.ext
  · rw [Complex.conj_re,sextic_real,sextic_real,ray_re,ray_im,ray_re,ray_im,cos_add_pi_div_two,
      sin_add_pi_div_two,sixReal,sixReal]
    ring
  rw [Complex.conj_im,sextic_imag,sextic_imag,ray_re,ray_im,ray_re,ray_im,cos_add_pi_div_two,
    sin_add_pi_div_two,sixImag,sixImag]
  ring

end
end StructureCompetition.Angular
