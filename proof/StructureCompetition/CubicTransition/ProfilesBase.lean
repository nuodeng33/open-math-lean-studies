module

public import StructureCompetition.Spacing.Linear
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# Critical profile of the cubic transition (§1)

The first variable of the edge cost is the scaled gap, followed by
the left endpoint. The gauge takes the level first and the point last.
All exponents are real, including t=1.
-/

@[expose] public section

namespace StructureCompetition.CubicTransition

open Filter Topology Set MeasureTheory Spacing

variable {t α c x v : ℝ}

noncomputable def criticalR (t : ℝ) : ℝ := t / (t+1)

noncomputable def criticalM (t x : ℝ) : ℝ :=
  x ^ criticalR t + (1-x) ^ criticalR t

noncomputable def criticalA (t c x : ℝ) : ℝ :=
  c ^ (1/(t+1)) * criticalM t x

/-- The two branches of equation (2) as a function of A. -/
noncomputable def gaugeBranch (t α w : ℝ) : ℝ :=
  if -α ≤ w then (t+1)*w + t*α else w ^ (t+1) / (-α) ^ t

noncomputable def criticalG (t α c x : ℝ) : ℝ :=
  gaugeBranch t α (criticalA t c x)

/-- Numerator in the constrained maximum of equation (4). -/
noncomputable def costBranch (t α v : ℝ) : ℝ :=
  if -α ≤ v then (max (v-t*α) 0 / (t+1)) ^ (t+1) else v * (-α) ^ t

noncomputable def criticalL (t α v x : ℝ) : ℝ :=
  costBranch t α v / criticalM t x ^ (t+1)

lemma criticalR_bounds (ht : 1 ≤ t) : 0 < criticalR t ∧ criticalR t < 1 := by
  have hp : 0 < t+1 := by linarith
  exact ⟨div_pos (by linarith) hp, (div_lt_one hp).mpr (lt_add_one _)⟩

lemma criticalM_bounds (ht : 1 ≤ t) (hx : x ∈ Icc (0:ℝ) 1) :
    1 ≤ criticalM t x ∧ criticalM t x ≤ 2 := by
  obtain ⟨h0, h1⟩ := criticalR_bounds ht
  have hy : 1-x ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr hx.2, sub_le_self _ hx.1⟩
  unfold criticalM
  exact ⟨by linarith [Real.self_le_rpow_of_le_one hx.1 hx.2 h1.le,
      Real.self_le_rpow_of_le_one hy.1 hy.2 h1.le],
    by linarith [Real.rpow_le_one hx.1 hx.2 h0.le, Real.rpow_le_one hy.1 hy.2 h0.le]⟩

lemma criticalM_pos (ht : 1 ≤ t) (hx : x ∈ Icc (0:ℝ) 1) :
    0 < criticalM t x := zero_lt_one.trans_le (criticalM_bounds ht hx).1

lemma criticalM_endpoints (ht : 1 ≤ t) : criticalM t 0 = 1 ∧ criticalM t 1 = 1 := by
  simp [criticalM, Real.zero_rpow (criticalR_bounds ht).1.ne']

lemma criticalM_reflect (t x : ℝ) : criticalM t (1-x) = criticalM t x := by
  simp [criticalM, add_comm]

lemma continuous_criticalM (ht : 1 ≤ t) : Continuous (criticalM t) :=
  (Real.continuous_rpow_const (criticalR_bounds ht).1.le).add
    ((Real.continuous_rpow_const (criticalR_bounds ht).1.le).comp (continuous_const.sub continuous_id))

lemma criticalM_half (ht : 1 ≤ t) : criticalM t (1/2) = (2:ℝ) ^ (1/(t+1)) := by
  have hr' : 1/(t+1) = 1-criticalR t := by
    unfold criticalR
    have : 0 < t+1 := by linarith
    field_simp
    ring
  rw [hr', Real.rpow_sub (by norm_num : (0:ℝ) < 2), Real.rpow_one]
  rw [criticalM, show 1 - 1/2 = (1/2:ℝ) by norm_num, one_div, Real.inv_rpow (by norm_num), div_eq_mul_inv]
  ring

/-- The sharp uniform bound is attained at x=1/2. -/
theorem criticalM_sharp_le (ht : 1 ≤ t) (hx : x ∈ Icc (0:ℝ) 1) :
    criticalM t x ≤ (2:ℝ) ^ (1/(t+1)) := by
  obtain ⟨hr, h1⟩ := criticalR_bounds ht
  have h := (Real.concaveOn_rpow hr.le h1.le).2 (show x ∈ Ici (0:ℝ) from hx.1)
    (show 1-x ∈ Ici (0:ℝ) from sub_nonneg.mpr hx.2)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  simp only [smul_eq_mul, show 1/2*x + 1/2*(1-x) = (1/2:ℝ) by ring] at h
  rw [← criticalM_half ht]
  unfold criticalM
  rw [show 1 - 1/2 = (1/2:ℝ) by norm_num]
  linarith

theorem criticalM_pow_le_two (ht : 1 ≤ t) (hx : x ∈ Icc (0:ℝ) 1) :
    criticalM t x ^ (t+1) ≤ 2 := by
  have hp : 0 < t+1 := by linarith
  have h := Real.rpow_le_rpow (criticalM_pos ht hx).le (criticalM_sharp_le ht hx) hp.le
  rwa [← Real.rpow_mul (by norm_num), one_div_mul_cancel hp.ne', Real.rpow_one] at h

lemma criticalA_pos (ht : 1 ≤ t) (hc : 0 < c) (hx : x ∈ Icc (0:ℝ) 1) :
    0 < criticalA t c x := mul_pos (Real.rpow_pos_of_pos hc _) (criticalM_pos ht hx)

lemma criticalA_bounds (ht : 1 ≤ t) (hc : 0 ≤ c) (hx : x ∈ Icc (0:ℝ) 1) :
    c ^ (1/(t+1)) ≤ criticalA t c x ∧ criticalA t c x ≤ c ^ (1/(t+1)) * 2 := by
  obtain ⟨hl, hu⟩ := criticalM_bounds ht hx
  exact ⟨le_mul_of_one_le_right (Real.rpow_nonneg hc _) hl,
    mul_le_mul_of_nonneg_left hu (Real.rpow_nonneg hc _)⟩

lemma criticalA_pow (ht : 1 ≤ t) (hc : 0 ≤ c) (hx : x ∈ Icc (0:ℝ) 1) :
    criticalA t c x ^ (t+1) = c * criticalM t x ^ (t+1) := by
  rw [criticalA, Real.mul_rpow (Real.rpow_nonneg hc _) (criticalM_pos ht hx).le,
    ← Real.rpow_mul hc, one_div_mul_cancel (by linarith : t+1 ≠ 0), Real.rpow_one]

lemma criticalA_strict (ht : 1 ≤ t) (hx : x ∈ Icc (0:ℝ) 1) :
    StrictMonoOn (fun c => criticalA t c x) (Ici 0) := by
  intro c hc d _ hcd
  exact mul_lt_mul_of_pos_right
    (Real.rpow_lt_rpow (show 0 ≤ c from hc) hcd (one_div_pos.mpr (by linarith : 0 < t+1)))
    (criticalM_pos ht hx)

lemma continuous_criticalA (ht : 1 ≤ t) : Continuous (Function.uncurry (criticalA t)) := by
  have hp : 0 < t+1 := by linarith
  exact ((Real.continuous_rpow_const (by positivity : (0:ℝ) ≤ 1/(t+1))).comp continuous_fst).mul
    ((continuous_criticalM ht).comp continuous_snd)

end StructureCompetition.CubicTransition
