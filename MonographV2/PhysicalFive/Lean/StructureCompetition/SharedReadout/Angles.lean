module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/-!
# Separation from a zero of a product on a great circle

For the lower bound in SHARED-READOUT §1 only the equal-width zone
inequality is needed. Here is a proof of its univariate step. A homogeneous
trigonometric polynomial of degree n on (0,π) is sin(t)^n times a polynomial
of degree at most n in cot(t). Compare it with a slightly shifted cosine
and use strict sign changes to avoid any assumptions on simple roots.
-/

@[expose] public section

namespace StructureCompetition.SharedReadout

open Set Real Polynomial

/-- Half the angular separation in an equally spaced projective grid. -/
noncomputable def radius (k : ℕ) : ℝ := π / (2 * k)

theorem radius_pos {k : ℕ} (hk : 0 < k) : 0 < radius k := by
  unfold radius
  positivity

theorem radius_antitone {j k : ℕ} (hj : 0 < j) (hjk : j ≤ k) : radius k ≤ radius j := by
  unfold radius
  exact div_le_div_of_nonneg_left pi_pos.le (by positivity) (by gcongr)

theorem radius_le_half_pi {k : ℕ} (hk : 0 < k) : radius k ≤ π / 2 := by
  simpa [radius] using radius_antitone (j := 1) (by decide) hk

theorem sin_radius_pos {k : ℕ} (hk : 0 < k) : 0 < sin (radius k) :=
  sin_pos_of_pos_of_lt_pi (radius_pos hk)
    ((radius_le_half_pi hk).trans_lt (half_lt_self pi_pos))

theorem sin_radius_antitone {j k : ℕ} (hj : 0 < j) (hjk : j ≤ k) :
    sin (radius k) ≤ sin (radius j) :=
  sin_le_sin_of_le_of_le_pi_div_two
    ((neg_nonpos.mpr pi_div_two_pos.le).trans (radius_pos (hj.trans_le hjk)).le)
    (radius_le_half_pi hj) (radius_antitone hj hjk)

private theorem trig_polynomials (φ : ℝ) (n : ℕ) :
    ∃ P Q : ℝ[X], P.natDegree ≤ n ∧ Q.natDegree ≤ n ∧
      ∀ t : ℝ, sin t ≠ 0 →
        cos (n * t + φ) = sin t ^ n * P.eval (cos t / sin t) ∧
        sin (n * t + φ) = sin t ^ n * Q.eval (cos t / sin t) := by
  induction n with
  | zero => exact ⟨C (cos φ), C (sin φ), by simp⟩
  | succ n ih =>
    obtain ⟨P, Q, hp, hq, he⟩ := ih
    have deg {R : ℝ[X]} (h : R.natDegree ≤ n) : (R * X).natDegree ≤ n + 1 :=
      natDegree_mul_le.trans (Nat.add_le_add h (by simp))
    refine ⟨P * X - Q, Q * X + P,
      (natDegree_sub_le ..).trans (max_le (deg hp) (hq.trans (Nat.le_succ _))),
      (natDegree_add_le ..).trans (max_le (deg hq) (hp.trans (Nat.le_succ _))), ?_⟩
    intro t ht
    rw [Nat.cast_succ, show (n + 1 : ℝ) * t + φ = n * t + φ + t by ring,
      cos_add, sin_add ((n:ℝ) * t + φ) t, (he t ht).1, (he t ht).2, pow_succ, eval_sub, eval_add,
      eval_mul, eval_mul, eval_X]
    constructor <;> field_simp

private theorem cot_strictAnti : StrictAntiOn (fun t => cos t / sin t) (Ioo 0 π) := by
  intro a ha b hb hab
  apply (div_lt_div_iff₀ (sin_pos_of_mem_Ioo hb) (sin_pos_of_mem_Ioo ha)).mpr
  have h := sin_pos_of_pos_of_lt_pi (sub_pos.mpr hab)
    (show b - a < π from sub_lt_self _ ha.1 |>.trans hb.2)
  rw [sin_sub] at h
  linarith

private theorem too_many_changes {n : ℕ} {F : ℝ → ℝ} {P : ℝ[X]}
    (hF : Continuous F) (hP : P.natDegree ≤ n)
    (he : ∀ t ∈ Ioo 0 π, F t = sin t ^ n * P.eval (cos t / sin t))
    (z : ℕ → ℝ) (hm : StrictMono z) (h0 : z 0 = 0) (hπ : z (n+1) < π)
    (hs : ∀ j ≤ n+1, 0 < (-1 : ℝ)^j * F (z j)) : False := by
  have hne : P ≠ 0 := by
    intro hp
    have h := hs 1 (Nat.succ_pos _)
    rw [he _ ⟨h0 ▸ hm (Nat.zero_lt_one), (hm.monotone (Nat.succ_pos _)).trans_lt hπ⟩, hp] at h
    simp at h
  have root (i : Fin (n+1)) : ∃ t ∈ Ioo (z i) (z (i+1)), F t = 0 := by
    have ha := hs i i.isLt.le
    have hb := hs (i+1) i.isLt
    rw [pow_succ] at hb
    have hle := (hm (Nat.lt_succ_self i)).le
    rcases neg_one_pow_eq_or ℝ i with hi | hi
    · rw [hi] at ha hb
      exact intermediate_value_Ioo' hle hF.continuousOn (show 0 ∈ Ioo _ _ by
        constructor <;> linarith)
    · rw [hi] at ha hb
      exact intermediate_value_Ioo hle hF.continuousOn (show 0 ∈ Ioo _ _ by
        constructor <;> linarith)
  choose t ht hz using root
  have htπ (i : Fin (n+1)) : t i ∈ Ioo 0 π :=
    ⟨h0 ▸ (hm.monotone (Nat.zero_le i.val)).trans_lt (ht i).1,
      (ht i).2.trans ((hm.monotone i.isLt).trans_lt hπ)⟩
  have htm : StrictMono t := by
    intro i j hij
    exact (ht i).2.trans ((hm.monotone (show i.val + 1 ≤ j.val from hij)).trans_lt (ht j).1)
  let r := fun i => cos (t i) / sin (t i)
  have hr : StrictAnti r := fun i j hij => cot_strictAnti (htπ i) (htπ j) (htm hij)
  have hsub : (Finset.univ.image r).val ⊆ P.roots := by
    intro a ha
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_val.mp ha)
    apply (mem_roots hne).mpr
    exact (mul_eq_zero.mp ((he (t i) (htπ i)).symm.trans (hz i))).resolve_left
      (pow_ne_zero _ (sin_pos_of_mem_Ioo (htπ i)).ne')
  have bad := (card_le_degree_of_subset_roots hsub).trans hP
  rw [Finset.card_image_of_injective _ hr.injective, Finset.card_fin] at bad
  exact Nat.not_succ_le_self _ bad

private noncomputable def switch (n : ℕ) (x φ : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => x
  | j+2 => (((j:ℝ)+1)*π - φ)/n

private theorem switch_mono {n : ℕ} (hn : 0 < n) {x φ : ℝ} (hx : 0 < x)
    (h : n*x+φ < π/2) : StrictMono (switch n x φ) := by
  have hn' : (0:ℝ) < n := by positivity
  apply strictMono_nat_of_lt_succ
  rintro (_|_|j)
  · exact hx
  · simp only [switch, Nat.cast_zero, zero_add, one_mul]
    exact (lt_div_iff₀ hn').mpr (by linarith [pi_pos])
  · rw [switch,switch,Nat.cast_succ]
    exact div_lt_div_of_pos_right (by linarith [pi_pos]) hn'

private theorem switch_end {n : ℕ} (hn : 0 < n) (x : ℝ) {φ : ℝ} (hp : 0 < φ) :
    switch n x φ (n+1) < π := by
  obtain _|n := n
  · omega
  rw [switch,Nat.cast_succ]
  exact (div_lt_iff₀ (by positivity)).mpr (by linarith)

/-- Separation of any positive zero from a normalized maximum.
Only the polynomial chart on the open semicircle is needed. -/
theorem first_zero_bound {n : ℕ} (hn : 0 < n) {F : ℝ → ℝ} {P : ℝ[X]}
    (hF : Continuous F) (hP : P.natDegree ≤ n)
    (he : ∀ t ∈ Ioo 0 π, F t = sin t ^ n * P.eval (cos t / sin t))
    (hit : F 0 = 1) (cap : ∀ t, |F t| ≤ 1)
    {x : ℝ} (hx : 0 < x) (hz : F x = 0) : radius n ≤ x := by
  by_contra! h
  have hn' : (0:ℝ) < n := by positivity
  have hsmall : (n:ℝ)*x < π/2 := by
    unfold radius at h
    linarith [(lt_div_iff₀ (by positivity : (0:ℝ)<2*n)).mp h]
  obtain ⟨φ,hφ,hφ'⟩ := exists_between (sub_pos.mpr hsmall)
  have hpos : 0 < (n:ℝ)*x := mul_pos hn' hx
  have hp : φ < π/2 := by linarith
  have hc : cos φ < 1 := by
    simpa only [cos_zero] using cos_lt_cos_of_nonneg_of_le_pi_div_two le_rfl hp.le hφ
  let A := 1 + (1 - cos φ)/2
  have ha : 1 < A := by unfold A; linarith
  have ha' : A * cos φ < 1 := by unfold A; nlinarith [sq_nonneg (cos φ-1)]
  obtain ⟨Q,_,hq,_,eq⟩ := trig_polynomials φ n
  let D := fun t => F t - A*cos (n*t+φ)
  have hd : Continuous D := hF.sub
    (continuous_const.mul (continuous_cos.comp ((continuous_const.mul continuous_id').add continuous_const)))
  have deg : (P - C A * Q).natDegree ≤ n :=
    (natDegree_sub_le ..).trans (max_le hP ((natDegree_C_mul_le _ _).trans hq))
  have rep (t : ℝ) (ht : t ∈ Ioo 0 π) :
      D t = sin t^n * (P - C A * Q).eval (cos t / sin t) := by
    unfold D
    rw [he t ht, (eq t (sin_pos_of_mem_Ioo ht).ne').1,
      eval_sub,eval_mul,eval_C]
    ring
  refine too_many_changes hd deg rep (switch n x φ)
    (switch_mono hn hx (by linarith)) rfl (switch_end hn x hφ) ?_
  rintro (_|_|j) _
  · simpa only [switch,D,hit,mul_zero,zero_add,pow_zero,one_mul] using sub_pos.mpr ha'
  · have hc' : 0 < cos (n*x+φ) :=
      cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith⟩
    change 0 < (-1:ℝ)^1 * D x
    simp only [D,hz,pow_one,zero_sub,neg_one_mul,neg_neg]
    exact mul_pos (zero_lt_one.trans ha) hc'
  · let z := switch n x φ (j+2)
    have atz : n*z+φ = ((j+1:ℕ):ℝ)*π := by
      unfold z
      rw [switch,Nat.cast_succ]
      field_simp
      ring
    change 0 < (-1:ℝ)^(j+2) * (F z - A*cos (n*z+φ))
    rw [atz,cos_nat_mul_pi,pow_succ _ (j+1)]
    rcases neg_one_pow_eq_or ℝ (j+1) with he|he
    · rw [he]
      nlinarith [(abs_le.mp (cap z)).2]
    · rw [he]
      nlinarith [(abs_le.mp (cap z)).1]

/-- A product of k real linear forms on the unit circle cannot vanish
closer than π/(2k) to a point where its absolute value is maximal. -/
theorem product_zero_bound {k : ℕ} (hk : 0 < k) (a b : Fin k → ℝ)
    (h0 : (∏ i, a i) ≠ 0)
    (hmax : ∀ t : ℝ, |∏ i, (a i*cos t + b i*sin t)| ≤ |∏ i, a i|)
    {x : ℝ} (hx : 0 < x) (hz : (∏ i, (a i*cos x + b i*sin x)) = 0) :
    radius k ≤ x := by
  let L := fun i => C (a i)*X + C (b i)
  let P := C (∏ i, a i)⁻¹ * ∏ i, L i
  let F := fun t : ℝ => (∏ i, (a i*cos t + b i*sin t))/(∏ i, a i)
  have degree : P.natDegree ≤ k := by
    apply (natDegree_C_mul_le _ _).trans
    apply (natDegree_prod_le ..).trans
    suffices h : ∀ i, (L i).natDegree ≤ 1 by
      simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
    intro i
    exact (natDegree_add_le ..).trans
      (max_le ((natDegree_C_mul_le _ _).trans (by simp)) (by simp))
  have hF : Continuous F := by
    unfold F
    exact (continuous_finsetProd _ fun i _ =>
      (continuous_const.mul continuous_cos).add (continuous_const.mul continuous_sin)).div_const _
  have he (t : ℝ) (ht : t ∈ Ioo 0 π) :
      F t = sin t^k * P.eval (cos t / sin t) := by
    have hsin := (sin_pos_of_mem_Ioo ht).ne'
    have fac (i : Fin k) : a i*cos t + b i*sin t = sin t*(L i).eval (cos t / sin t) := by
      simp only [L,eval_add,eval_mul,eval_C,eval_X]
      field_simp
    simp only [F,P,fac,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
      eval_mul,eval_C,eval_prod]
    ring
  refine first_zero_bound hk hF degree he ?_ ?_ hx ?_
  · simpa only [F,cos_zero,sin_zero,mul_one,mul_zero,add_zero] using div_self h0
  · intro t
    unfold F
    rw [abs_div]
    exact (div_le_one (abs_pos.mpr h0)).mpr (hmax t)
  · simp [F,hz]


end StructureCompetition.SharedReadout
