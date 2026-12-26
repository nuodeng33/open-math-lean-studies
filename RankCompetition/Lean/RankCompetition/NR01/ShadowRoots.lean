module

public import RankCompetition.NR01.ShadowPacket

/-!
# Oriented sides and parallel chords of the roots of unity
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Real
open scoped ComplexConjugate
namespace RankCompetition.NR01.Odd.Gon

variable {n : ℕ}

def spin (n : ℕ) : ℂ := Complex.exp (2 * (π : ℂ) * Complex.I / n)

theorem spin_step [NeZero n] (i : Fin n) :
    root (Pair.succIndex i) = spin n * root i := by
  rw [root_power,root_power]
  unfold Pair.succIndex spin
  split
  · exact pow_succ' _ _
  · rename_i h
    have e : i.val + 1 = n := by omega
    rw [← pow_succ',e,(Complex.isPrimitiveRoot_exp n (NeZero.ne _)).pow_eq_one]
    exact pow_zero _

def score (u v : ℂ) : ℝ := (u * conj v).re

theorem score_angle (i j : Fin n) :
    score (root j) (root i) = cos (ray j - ray i) := by
  simp [score,Real.cos_sub]

theorem spin_angle (i j : Fin n) :
    score (root j) (spin n * root i) = cos (ray j - ray i - 2 * theta n) := by
  have he : spin n * root i =
      Complex.exp (((ray i + 2 * theta n : ℝ) : ℂ) * Complex.I) := by
    unfold spin root theta
    rw [← Complex.exp_add]
    push_cast
    congr 1
    ring
  rw [he,show ray j - ray i - 2 * theta n = ray j - (ray i + 2 * theta n) by ring]
  simp only [score,Complex.mul_re,Complex.conj_re,Complex.conj_im,
    Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,root_re,root_im,Real.cos_sub]
  ring

private theorem nearer (i j : Fin n) (hij : i.val < j.val) :
    score (root j) (root i) ≤ score (root j) (spin n * root i) ∨
    score (root i) (root j) ≤ score (root i) (spin n * root j) := by
  rw [score_angle,spin_angle,score_angle,spin_angle]
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  have ht := positive_step hn
  have h1 : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast hij
  have h2 : (j.val : ℝ) + 1 ≤ n := by exact_mod_cast j.isLt
  have h3 : 0 ≤ (i.val : ℝ) := by positivity
  have hd : 2 * theta n ≤ ray j - ray i := by
    unfold ray
    nlinarith [mul_le_mul_of_nonneg_right h1 ht.le]
  have hd' : 2 * theta n ≤ 2 * π - (ray j - ray i) := by
    unfold ray
    nlinarith [mul_le_mul_of_nonneg_right h2 ht.le, mul_nonneg h3 ht.le, full_turn hn]
  by_cases h : ray j - ray i ≤ π
  · exact Or.inl (Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) h (by linarith))
  right
  have he : cos (ray i - ray j) = cos (2 * π - (ray j - ray i)) := by
    rw [cos_two_pi_sub,← cos_neg (ray i - ray j),neg_sub]
  have hf : cos (ray i - ray j - 2 * theta n) =
      cos (2 * π - (ray j - ray i) - 2 * theta n) := by
    rw [show 2 * π - (ray j - ray i) - 2 * theta n =
      2 * π - (-(ray i - ray j - 2 * theta n)) by ring, cos_two_pi_sub,cos_neg]
  rw [he,hf]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)

theorem choose_nearer {u v : ℂ} (hn : 0 < n) (hu : u ^ n = 1) (hv : v ^ n = 1)
    (hne : u ≠ v) :
    score v u ≤ score v (spin n * u) ∨ score u v ≤ score u (spin n * v) := by
  let : NeZero n := ⟨hn.ne'⟩
  have hroot (w : ℂ) (hw : w ^ n = 1) : ∃ i : Fin n, w = root i := by
    obtain ⟨k,hk,rfl⟩ := (Complex.isPrimitiveRoot_exp n hn.ne').eq_pow_of_pow_eq_one hw
    exact ⟨⟨k,hk⟩,(root_power (⟨k,hk⟩ : Fin n)).symm⟩
  obtain ⟨i,rfl⟩ := hroot _ hu
  obtain ⟨j,rfl⟩ := hroot _ hv
  rcases lt_or_gt_of_ne (show i.val ≠ j.val from fun h => hne (congrArg root (Fin.ext h))) with h|h
  · exact nearer i j h
  exact (nearer j i h).symm

theorem unit_conj (hn : 0 < n) {u : ℂ} (hu : u ^ n = 1) : u * conj u = 1 := by
  rw [Complex.mul_conj',Complex.norm_eq_one_of_pow_eq_one hu hn.ne']
  simp

theorem nonzero (hn : 0 < n) {u : ℂ} (hu : u ^ n = 1) : u ≠ 0 := by
  rintro rfl
  simpa using unit_conj hn hu

private theorem unit_sq (hn : 0 < n) {u : ℂ} (hu : u ^ n = 1) :
    u.re ^ 2 + u.im ^ 2 = 1 := by
  simpa [Complex.mul_re,sq] using congrArg Complex.re (unit_conj hn hu)

/-- The orientation is relevant. Positive multiples of a direction start
on the same open semicircle. -/
theorem inward (hn : 0 < n) {u v x y : ℂ} (hx : x ^ n = 1) (hy : y ^ n = 1)
    (hne : x ≠ y) {t : ℝ} (ht : 0 < t) (h : y - x = t • (v - u)) :
    score x v < score x u := by
  have hpos : 0 < (x.re - y.re) ^ 2 + (x.im - y.im) ^ 2 := by
    rcases not_and_or.mp (show ¬ (x.re = y.re ∧ x.im = y.im) from
      fun e => hne (Complex.ext e.1 e.2)) with h'|h'
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr h')) (sq_nonneg _)
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (sub_ne_zero.mpr h'))
  have hl : score x y < score x x := by
    simp only [score,Complex.mul_re,Complex.conj_re,Complex.conj_im]
    nlinarith [unit_sq hn hx,unit_sq hn hy]
  have he : score x y - score x x = t * (score x v - score x u) := by
    have h' : y = t • (v-u) + x := sub_eq_iff_eq_add.mp h
    rw [h']
    simp only [score,Complex.mul_re,Complex.conj_re,Complex.conj_im,
      Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.smul_re,
      Complex.smul_im,smul_eq_mul]
    ring
  apply sub_neg.mp
  exact neg_of_mul_neg_right (he ▸ sub_neg.mpr hl) ht.le

theorem parallel_product (hn : 0 < n) {u v x y : ℂ}
    (hu : u ^ n = 1) (hv : v ^ n = 1) (hx : x ^ n = 1) (hy : y ^ n = 1)
    (hne : x ≠ y) {t : ℝ} (h : y - x = t • (v - u)) : x * y = u * v := by
  have key {a b : ℂ} (ha : a ^ n = 1) (hb : b ^ n = 1) :
      a * b * conj (b-a) = -(b-a) := by
    rw [map_sub]
    linear_combination a * unit_conj hn hb - b * unit_conj hn ha
  apply mul_right_cancel₀ (show conj (y-x) ≠ 0 from (map_ne_zero _).mpr (sub_ne_zero.mpr hne.symm))
  rw [key hx hy,h,Complex.real_smul,map_mul,Complex.conj_ofReal]
  linear_combination -(t : ℂ) * key hu hv

end RankCompetition.NR01.Odd.Gon
