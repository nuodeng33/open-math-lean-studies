module

public import StructureCompetition.CubicTransition.ProfilesIntegral

/-!
# Explicit critical levels for zero and negative drift

The negative branch may include equality at the switch. The sharp
bound M(x)^(t+1) ≤ 2 is what permits the condition α ≤ -2 I_t.
-/

@[expose] public section

namespace StructureCompetition.CubicTransition

open Filter Topology Set MeasureTheory Spacing

variable {t α c x v : ℝ}

private lemma level_of_factor {f g : ℝ → ℝ} (hf : Positive f)
    (he : ∀ x ∈ Icc (0:ℝ) 1, g x = total f * f x) : total g = 1 := by
  have heq : total g = ∫ u in (0:ℝ)..1, (f u)⁻¹ / total f := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le zero_le_one] at hu
    dsimp only
    rw [he _ hu, mul_inv, inv_mul_eq_div]
  rw [heq, intervalIntegral.integral_div]
  exact div_self hf.total_pos.ne'

lemma criticalM_positive (ht : 1 ≤ t) : Positive (criticalM t) :=
  ⟨fun _ hx => criticalM_pos ht hx, (continuous_criticalM ht).continuousOn⟩

lemma criticalM_pow_positive (ht : 1 ≤ t) : Positive (fun x => criticalM t x ^ (t+1)) :=
  ⟨fun _ hx => Real.rpow_pos_of_pos (criticalM_pos ht hx) _,
    ((continuous_criticalM ht).rpow_const (fun _ => Or.inr (by linarith))).continuousOn⟩

noncomputable def criticalI (t : ℝ) := total (fun x => criticalM t x ^ (t+1))

lemma criticalI_pos (ht : 1 ≤ t) : 0 < criticalI t := (criticalM_pow_positive ht).total_pos

lemma criticalI_integral (ht : 1 ≤ t) :
    criticalI t = ∫ x in (0:ℝ)..1, criticalM t x ^ (-t-1) := by
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le zero_le_one] at hx
  dsimp only
  rw [show -t-1 = -(t+1) by ring, Real.rpow_neg (criticalM_pos ht hx).le]

theorem critical_zero_drift (ht : 1 ≤ t) :
    IsLevel 0 (criticalG t 0) ((1/(t+1) * total (criticalM t)) ^ (t+1)) := by
  have hp : 0 < t+1 := by linarith
  have hm := (criticalM_positive ht).total_pos
  let a := 1/(t+1) * total (criticalM t)
  have ha : 0 < a := mul_pos (by positivity) hm
  change IsLevel _ _ (a ^ (t+1))
  refine ⟨Real.rpow_pos_of_pos ha _, level_of_factor (criticalM_positive ht) ?_⟩
  intro x hx
  have he : (a ^ (t+1)) ^ (1/(t+1)) = a := by
    rw [one_div, Real.rpow_rpow_inv ha.le hp.ne']
  have hb : -(0:ℝ) ≤ criticalA t (a ^ (t+1)) x := by
    rw [neg_zero]
    exact (criticalA_pos ht (Real.rpow_pos_of_pos ha _) hx).le
  rw [criticalG, gaugeBranch, ite_eq_left hb, criticalA, he]
  unfold a
  field_simp
  ring

lemma gaugeBranch_eq_low (ht : 1 ≤ t) {w : ℝ} (hw : 0 ≤ w) (h : w ≤ -α) :
    gaugeBranch t α w = w ^ (t+1) / (-α) ^ t := by
  rcases h.eq_or_lt with he|he
  · rw [gaugeBranch, ite_eq_left he.ge]
    exact gauge_join ht hw he.symm
  · rw [gaugeBranch, ite_eq_right he.not_ge]

theorem critical_negative_drift (ht : 1 ≤ t) (hα : α ≤ -2 * criticalI t) :
    IsLevel 0 (criticalG t α) ((-α) ^ t * criticalI t) := by
  have hi := criticalI_pos ht
  have ha : 0 < -α := by linarith
  have hd := Real.rpow_pos_of_pos ha t
  let c := (-α) ^ t * criticalI t
  have hc : 0 < c := mul_pos hd hi
  refine ⟨hc, level_of_factor (criticalM_pow_positive ht) ?_⟩
  intro x hx
  have hw := criticalA_pos ht hc hx
  have hl : criticalA t c x ≤ -α := by
    apply (Real.rpow_le_rpow_iff hw.le ha.le (by linarith : 0 < t+1)).mp
    rw [criticalA_pow ht hc.le hx, Real.rpow_add_one ha.ne']
    have hle := mul_le_mul_of_nonneg_left (criticalM_pow_le_two ht hx) hi.le
    unfold c
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) hd.le
  change gaugeBranch t α (criticalA t c x) = criticalI t * criticalM t x ^ (t+1)
  rw [gaugeBranch_eq_low ht hw.le hl, criticalA_pow ht hc.le hx]
  unfold c
  rw [mul_assoc, mul_div_cancel_left₀ _ hd.ne']

end StructureCompetition.CubicTransition
