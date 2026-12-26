module

public import RankCompetition.NR01.ShadowScale
public import RankCompetition.NR01.ShadowRun

/-!
# Chord distances under a common transverse change of coordinates
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Real
open scoped ComplexConjugate
namespace RankCompetition.NR01.Odd.Gon

variable {n : ℕ}

theorem self_score (hn : 0 < n) {u : ℂ} (hu : u ^ n = 1) : score u u = 1 := by
  rw [score,unit_conj hn hu,Complex.one_re]

theorem scaled_score (u v : ℂ) (a b : ℝ) :
    score (a • u - b • v) (a • u - b • v) =
      a ^ 2 * score u u + b ^ 2 * score v v - 2 * a * b * score u v := by
  simp only [score,Complex.mul_re,Complex.conj_re,Complex.conj_im,Complex.sub_re,
    Complex.sub_im,Complex.smul_re,Complex.smul_im,smul_eq_mul]
  ring

theorem chord_relation (hn : 0 < n) {u v x y : ℂ}
    (hu : u ^ n = 1) (hv : v ^ n = 1) (hx : x ^ n = 1) (hy : y ^ n = 1)
    {a b t : ℝ} (ht : 0 < t) (he : 1 - b = t * (1-a))
    (h : y - b • v = t • (x - a • u)) :
    1 - score y x = a*b*(1 - score v u) := by
  have h' : (1:ℝ) • y - t • x = b • v - (t*a) • u := by
    rw [one_smul, mul_smul,sub_eq_sub_iff_sub_eq_sub]
    simpa only [smul_sub] using h
  have hs := scaled_score y x 1 t
  rw [h',scaled_score,self_score hn hy,self_score hn hx,self_score hn hv,self_score hn hu] at hs
  apply mul_left_cancel₀ (show (2:ℝ) * t ≠ 0 from by positivity)
  linear_combination -hs - (1-t + (b-t*a)) * he

theorem side_score (hn : 0 < n) {u : ℂ} (hu : u ^ n = 1) :
    score (spin n * u) u = cos (2*theta n) := by
  have e : spin n = Complex.exp (((2*theta n : ℝ) : ℂ) * Complex.I) := by
    unfold spin theta
    push_cast
    congr 1
    ring
  rw [score,mul_assoc,unit_conj hn hu,mul_one,e,Complex.exp_ofReal_mul_I_re]

theorem step_lt (hn : 3 ≤ n) : cos (2*theta n) < 1 := by
  have ht := positive_step (n := n) (by omega)
  have hp := theta_lt hn
  exact (cos_lt_cos_of_nonneg_of_le_pi (by rfl : (0:ℝ) ≤ 0)
    (by linarith : 2*theta n ≤ π) (by linarith)).trans_eq cos_zero

theorem chord_score (hn : 3 ≤ n) {u v : ℂ} (hu : u ^ n = 1) (hv : v ^ n = 1)
    (he : u ≠ v) : score u v ≤ cos (2*theta n) := by
  let : NeZero n := ⟨by omega⟩
  have hp : 0 < n := by omega
  have hζ := Complex.isPrimitiveRoot_exp n hp.ne'
  have hz : (u * conj v) ^ n = 1 := by rw [mul_pow,hu,← map_pow,hv,map_one,one_mul]
  obtain ⟨k,hk,heq⟩ := hζ.eq_pow_of_pow_eq_one hz
  have hpos : 0 < k := by
    by_contra! h
    have h0 : k = 0 := by omega
    rw [h0,pow_zero] at heq
    exact he (mul_right_cancel₀ ((map_ne_zero _).mpr (nonzero hp hv))
      (heq.symm.trans (unit_conj hp hv).symm))
  let j : Fin n := ⟨k,hk⟩
  have hroot : u * conj v = root j := by rw [root_power]; exact heq.symm
  rw [score,hroot,root_re]
  have h1 : (1:ℝ) ≤ k := by exact_mod_cast hpos
  have h2 : (k:ℝ) + 1 ≤ n := by exact_mod_cast hk
  have ht := positive_step hp
  have hl : 2*theta n ≤ ray j := by
    change 2*theta n ≤ 2*(k:ℝ)*theta n
    nlinarith [mul_le_mul_of_nonneg_right h1 ht.le]
  have hh : 2*theta n ≤ 2*π - ray j := by
    change 2*theta n ≤ 2*π - 2*(k:ℝ)*theta n
    nlinarith [mul_le_mul_of_nonneg_right h2 ht.le,full_turn hp]
  by_cases h : ray j ≤ π
  · exact cos_le_cos_of_nonneg_of_le_pi (by linarith) h hl
  rw [← cos_two_pi_sub (ray j)]
  exact cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) hh

theorem directed (hn : 3 ≤ n) {u v x y : ℂ} (hv : v ^ n = 1)
    (hu : u ^ n = 1) (hy : y ^ n = 1) (hne : v ≠ y)
    {a b t : ℝ} (ht : 0 < t) (hb : 1 ≤ b) (he : 1 - b = t * (1-a))
    (h : y - b • v = t • (x - a • u)) : score v x < score v u := by
  have hle : score v u ≤ 1 := by
    by_cases h' : v = u
    · subst u
      exact (self_score (n := n) (by omega) hv).le
    exact (chord_score hn hv hu h').trans (step_lt hn).le
  have hl := (chord_score hn hv hy hne).trans_lt (step_lt hn)
  have hd : score v y - b * score v v = t * (score v x - a * score v u) := by
    have h' := congrArg (score v) h
    simp only [score,Complex.mul_re,Complex.conj_re,Complex.conj_im,Complex.sub_re,
      Complex.sub_im,Complex.smul_re,Complex.smul_im,smul_eq_mul] at h' ⊢
    linear_combination h'
  rw [self_score (n := n) (by omega) hv] at hd
  have hr : t * (score v x - score v u) = score v y - 1 - (b-1) * (1-score v u) := by
    linear_combination -hd + score v u * he
  apply lt_of_mul_lt_mul_left _ ht.le
  have h0 := mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hle)
  linarith

end RankCompetition.NR01.Odd.Gon
