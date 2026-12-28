module

public import SignBudget.Critical
public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.Deriv.Pow

@[expose] public section

set_option autoImplicit false
open MvPolynomial Set Filter Topology
noncomputable section
namespace SignBudget.Pencil

variable {r d : ℕ} {F : Form r} {s t B : ℝ}

/-- The scalar penalty has minimum value one at one. -/
theorem one_le_scalarPenalty (hd : Odd d) (x : ℝ) :
    1 ≤ x ^ (d+1) - (d+1 : ℝ) * x + (d+1 : ℝ) := by
  by_cases hx : 0 ≤ x
  · have h := one_add_mul_le_pow (a := x - 1) (by linarith) (d+1)
    rw [show (1 : ℝ) + (x - 1) = x by ring, Nat.cast_add, Nat.cast_one] at h
    linarith
  · have h := hd.add_one.pow_nonneg x
    have hx' : x ≤ 0 := (le_of_not_ge hx)
    have hmul := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ (d+1 : ℝ) by positivity) hx'
    linarith [Nat.cast_nonneg (α := ℝ) d]

private theorem abs_le_scalarPenalty_add (hd : Odd d) (x : ℝ) :
    |x| ≤ x ^ (d+1) - (d+1 : ℝ) * x + (d+1 : ℝ) + (d+1 : ℝ) := by
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg hx]
    by_cases hsmall : x ≤ (d+2 : ℝ)
    · linarith [one_le_scalarPenalty hd x]
    have hpow := pow_le_pow_right₀ (show 1 ≤ x by linarith [Nat.cast_nonneg (α := ℝ) d])
      (show 2 ≤ d + 1 by have := hd.pos; omega)
    have hxlarge : (d+2 : ℝ) * x ≤ x * x :=
      mul_le_mul_of_nonneg_right (le_of_not_ge hsmall) hx
    nlinarith [Nat.cast_nonneg (α := ℝ) d]
  · have hn : x ≤ 0 := le_of_not_ge hx
    rw [abs_of_nonpos hn]
    have h := hd.add_one.pow_nonneg x
    have hmul := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) d) hn
    nlinarith [Nat.cast_nonneg (α := ℝ) d]

private theorem base_one_le (d : ℕ) : (1 : ℝ) ≤ seedBase d := by
  unfold seedBase
  norm_cast
  omega

theorem eval_penalty_sum (d : ℕ) (z : Fin r → ℝ) :
    eval z (penalty d r) =
      ∑ i : Fin r, (seedBase d : ℝ) ^ i.val *
        (z i ^ (d+1) - (d+1 : ℝ) * z i + (d+1 : ℝ)) := by
  simp [penalty]

theorem eval_objective_eq (d : ℕ) (F : Form r) (s : ℝ) (z : Fin r → ℝ) :
    eval z (objective d F s) = eval z (penalty d r) + s * eval z F := by
  simp [objective]

private theorem penalty_term (hd : Odd d) (z : Fin r → ℝ) (i : Fin r) :
    1 ≤ (seedBase d : ℝ) ^ i.val *
        (z i ^ (d+1) - (d+1 : ℝ) * z i + (d+1 : ℝ)) :=
  one_le_mul_of_one_le_of_one_le (one_le_pow₀ (base_one_le d)) (one_le_scalarPenalty hd (z i))

theorem card_le_penalty (hd : Odd d) (z : Fin r → ℝ) :
    (r : ℝ) ≤ eval z (penalty d r) := by
  rw [eval_penalty_sum]
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => penalty_term hd z i)

theorem penalty_nonneg (hd : Odd d) (z : Fin r → ℝ) : 0 ≤ eval z (penalty d r) :=
  (Nat.cast_nonneg _).trans (card_le_penalty hd z)

theorem penalty_pos (hd : Odd d) (hr : 0 < r) (z : Fin r → ℝ) :
    0 < eval z (penalty d r) :=
  (Nat.cast_pos.mpr hr).trans_le (card_le_penalty hd z)

theorem norm_le_penalty_add (hd : Odd d) (z : Fin r → ℝ) :
    ‖z‖ ≤ eval z (penalty d r) + (d+1 : ℝ) := by
  apply (pi_norm_le_iff_of_nonneg (add_nonneg (penalty_nonneg hd z) (by positivity))).2
  intro i
  rw [Real.norm_eq_abs, eval_penalty_sum]
  refine (abs_le_scalarPenalty_add hd (z i)).trans (add_le_add_left ?_ _)
  exact (le_mul_of_one_le_left (by linarith [one_le_scalarPenalty hd (z i)])
    (one_le_pow₀ (n := i.val) (base_one_le d))).trans
      (Finset.single_le_sum (fun j _ => zero_le_one.trans (penalty_term hd z j))
        (Finset.mem_univ i))

theorem penalty_le_objective (hF : ∀ z, 0 ≤ eval z F) (hs : 0 < s)
    (z : Fin r → ℝ) : eval z (penalty d r) ≤ eval z (objective d F s) := by
  rw [eval_objective_eq]
  exact le_add_of_nonneg_right (mul_nonneg hs.le (hF z))

theorem exists_min_objective (hd : Odd d) (hF : ∀ z, 0 ≤ eval z F) (hs : 0 < s) :
    ∃ z, ∀ x, eval z (objective d F s) ≤ eval x (objective d F s) := by
  let w : (Fin r → ℝ) → ℝ := fun z => eval z (objective d F s)
  let radius := w 0 + (d+1 : ℝ)
  have hl (z : Fin r → ℝ) : ‖z‖ ≤ w z + (d+1 : ℝ) :=
    (norm_le_penalty_add hd z).trans (add_le_add_left (penalty_le_objective hF hs z) _)
  have h0 : (0 : Fin r → ℝ) ∈ Metric.closedBall 0 radius := by
    simpa [Metric.mem_closedBall, dist_zero_right, radius] using hl 0
  obtain ⟨z, _, hz⟩ := (isCompact_closedBall (0 : Fin r → ℝ) radius).exists_isMinOn
    ⟨0, h0⟩ ((objective d F s).continuous_eval.continuousOn)
  refine ⟨z, fun x => ?_⟩
  by_cases hx : x ∈ Metric.closedBall 0 radius
  · exact hz hx
  · have hlarge : radius < ‖x‖ := by simpa [Metric.mem_closedBall] using hx
    have hw : w 0 ≤ w x := by unfold radius at hlarge; linarith [hl x]
    exact (hz h0).trans hw

/-- Evaluation along the i-th coordinate differentiates to formal partial evaluation. -/
theorem hasDerivAt_eval_update (p : Form r) (z : Fin r → ℝ) (i : Fin r) :
    HasDerivAt (fun x => eval (Function.update z i x) p)
      (eval z (pderiv i p)) (z i) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simpa [pderiv_C] using (hasDerivAt_const (z i) a)
  | add p q hp hq =>
    simpa only [map_add] using hp.fun_add hq
  | mul_X p j hp =>
    have hX : HasDerivAt (fun x => eval (Function.update z i x) (X j : Form r))
        (eval z (pderiv i (X j : Form r))) (z i) := by
      by_cases hji : j = i
      · subst j
        simpa using hasDerivAt_id' (z i)
      · simpa only [pderiv_X_of_ne hji, map_zero, eval_X,
          Function.update_of_ne hji] using (hasDerivAt_const (z i) (z j))
    simpa only [map_mul, map_add, pderiv_mul, Function.update_eq_self] using hp.fun_mul hX

theorem eval_pderiv_penalty (d : ℕ) (z : Fin r → ℝ) (i : Fin r) :
    eval z (pderiv i (penalty d r)) = leading d i * (z i ^ d - 1) := by
  rw [penalty, map_sum, map_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · rw [pderiv_C_mul, map_add, map_sub, pderiv_pow, pderiv_X_self,
      pderiv_C_mul, pderiv_X_self, pderiv_C]
    simp [leading]
    ring
  · intro j _ hji
    rw [pderiv_C_mul, map_add, map_sub, pderiv_pow, pderiv_X_of_ne hji,
      pderiv_C_mul, pderiv_X_of_ne hji, pderiv_C]
    simp

theorem stationary_of_min {z : Fin r → ℝ}
    (hz : ∀ x, eval z (objective d F s) ≤ eval x (objective d F s)) :
    stationary d F s z := by
  intro i
  have hmin : IsLocalMin (fun x => eval (Function.update z i x) (objective d F s))
      (z i) := by
    apply IsMinOn.isLocalMin _ (univ_mem : (Set.univ : Set ℝ) ∈ 𝓝 (z i))
    apply isMinOn_univ_iff.mpr
    intro x
    simpa only [Function.update_eq_self] using hz (Function.update z i x)
  have hzero := hmin.hasDerivAt_eq_zero
    (hasDerivAt_eval_update (objective d F s) z i)
  rw [objective, map_add, map_add, pderiv_C_mul, map_mul, eval_C,
    eval_pderiv_penalty] at hzero
  have hlead : 0 < leading d i := by
    unfold leading
    exact mul_pos (by positivity)
      (zero_lt_one.trans_le (one_le_pow₀ (base_one_le d)))
  rw [rhs, map_sub, map_one, map_mul, eval_C]
  field_simp
  nlinarith

theorem exists_stationary_min (hd : Odd d) (hF : ∀ z, 0 ≤ eval z F) (hs : 0 < s) :
    ∃ z, stationary d F s z ∧ ∀ x, eval z (objective d F s) ≤ eval x (objective d F s) := by
  obtain ⟨z, hz⟩ := exists_min_objective hd hF hs
  exact ⟨z, stationary_of_min hz, hz⟩

/-- Minimum value of the pencil, before division by its parameter. -/
def minObjective (d : ℕ) (F : Form r) (s : ℝ) := infVal (objective d F s)

theorem minObjective_eq_of_min {z : Fin r → ℝ}
    (hz : ∀ x, eval z (objective d F s) ≤ eval x (objective d F s)) :
    minObjective d F s = eval z (objective d F s) := by
  apply IsLeast.csInf_eq
  refine ⟨⟨z, rfl⟩, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact hz x

theorem minObjective_le (hd : Odd d) (hF : ∀ z, 0 ≤ eval z F) (hs : 0 < s)
    (x : Fin r → ℝ) : minObjective d F s ≤ eval x (objective d F s) := by
  obtain ⟨z, hz⟩ := exists_min_objective hd hF hs
  rw [minObjective_eq_of_min hz]
  exact hz x

theorem exists_stationary_value (hd : Odd d) (hF : ∀ z, 0 ≤ eval z F)
    (hs : 0 < s) :
    ∃ z, stationary d F s z ∧ eval z (objective d F s) = minObjective d F s := by
  obtain ⟨z, hz, hm⟩ := exists_stationary_min hd hF hs
  exact ⟨z, hz, (minObjective_eq_of_min hm).symm⟩

theorem minObjective_nonneg (hd : Odd d) (hF : ∀ z, 0 ≤ eval z F)
    (hs : 0 < s) : 0 ≤ minObjective d F s := by
  obtain ⟨z, hz⟩ := exists_min_objective hd hF hs
  rw [minObjective_eq_of_min hz]
  exact (penalty_nonneg hd z).trans (penalty_le_objective hF hs z)

theorem minObjective_pos (hd : Odd d) (hr : 0 < r) (hF : ∀ z, 0 ≤ eval z F)
    (hs : 0 < s) : 0 < minObjective d F s := by
  obtain ⟨z, hz⟩ := exists_min_objective hd hF hs
  rw [minObjective_eq_of_min hz]
  exact (penalty_pos hd hr z).trans_le (penalty_le_objective hF hs z)

theorem minObjective_comparison (hd : Odd d) (hF : ∀ z, 0 ≤ eval z F)
    (hs : 0 < s) (ht : 0 < t) :
    min 1 (t / s) * minObjective d F s ≤ minObjective d F t := by
  obtain ⟨z, hz⟩ := exists_min_objective hd hF ht
  rw [minObjective_eq_of_min hz]
  refine (mul_le_mul_of_nonneg_left (minObjective_le hd hF hs z)
    (le_min zero_le_one (div_nonneg ht.le hs.le))).trans ?_
  rw [eval_objective_eq, eval_objective_eq, mul_add, ← mul_assoc]
  exact add_le_add (mul_le_of_le_one_left (penalty_nonneg hd z) (min_le_left _ _))
    (mul_le_mul_of_nonneg_right ((le_div_iff₀ hs).mp (min_le_right _ _)) (hF z))

theorem continuousAt_minObjective (hd : Odd d) (hF : ∀ z, 0 ≤ eval z F)
    (hs : 0 < s) : ContinuousAt (minObjective d F) s := by
  obtain ⟨z, hz⟩ := exists_min_objective hd hF hs
  have lo : Tendsto (fun t => min 1 (t / s) * minObjective d F s) (𝓝 s)
      (𝓝 (minObjective d F s)) := by
    have cont : Continuous (fun t : ℝ => min 1 (t / s) * minObjective d F s) :=
      (continuous_const.min (continuous_id.div_const s)).mul continuous_const
    simpa [div_self hs.ne'] using cont.tendsto s
  have hi : Tendsto (fun t => eval z (objective d F t)) (𝓝 s)
      (𝓝 (minObjective d F s)) := by
    rw [minObjective_eq_of_min hz]
    simp only [eval_objective_eq]
    exact (continuous_const.add (continuous_id.mul continuous_const)).tendsto s
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi
  · filter_upwards [eventually_gt_nhds hs] with t ht
    exact minObjective_comparison hd hF hs ht
  · filter_upwards [eventually_gt_nhds hs] with t ht
    exact minObjective_le hd hF ht z

theorem continuousAt_minObjective_div (hd : Odd d) (hF : ∀ z, 0 ≤ eval z F)
    (hs : 0 < s) : ContinuousAt (fun t => minObjective d F t / t) s :=
  (continuousAt_minObjective hd hF hs).div continuousAt_id hs.ne'

theorem infVal_le_eval (hF : ∀ z, 0 ≤ eval z F) (x : Fin r → ℝ) :
    infVal F ≤ eval x F := by
  apply csInf_le _ (Set.mem_range_self x)
  refine ⟨0, ?_⟩
  rintro _ ⟨z, rfl⟩
  exact hF z

theorem infVal_nonneg (hF : ∀ z, 0 ≤ eval z F) : 0 ≤ infVal F := by
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨z, rfl⟩
  exact hF z

theorem card_add_mul_infVal_le (hd : Odd d) (hF : ∀ z, 0 ≤ eval z F)
    (hs : 0 < s) : (r : ℝ) + s * infVal F ≤ minObjective d F s := by
  obtain ⟨z, hz⟩ := exists_min_objective hd hF hs
  rw [minObjective_eq_of_min hz, eval_objective_eq]
  exact add_le_add (card_le_penalty hd z)
    (mul_le_mul_of_nonneg_left (infVal_le_eval hF z) hs.le)

theorem infVal_le_minObjective_div (hd : Odd d) (hF : ∀ z, 0 ≤ eval z F)
    (hs : 0 < s) : infVal F ≤ minObjective d F s / s := by
  rw [le_div_iff₀ hs, mul_comm]
  exact (le_add_of_nonneg_left (Nat.cast_nonneg r)).trans (card_add_mul_infVal_le hd hF hs)

theorem minObjective_div_le (hd : Odd d) (hF : ∀ z, 0 ≤ eval z F)
    (hs : 0 < s) (z : Fin r → ℝ) :
    minObjective d F s / s ≤ eval z (penalty d r) / s + eval z F := by
  refine (div_le_div_of_nonneg_right (minObjective_le hd hF hs z) hs.le).trans ?_
  rw [eval_objective_eq, add_div, mul_div_cancel_left₀ _ hs.ne']

theorem minObjective_div_strictAntiOn (hd : Odd d) (hr : 0 < r)
    (hF : ∀ z, 0 ≤ eval z F) :
    StrictAntiOn (fun s => minObjective d F s / s) (Ioi 0) := by
  intro s hs t ht hst
  dsimp only
  obtain ⟨z, hz⟩ := exists_min_objective hd hF hs
  refine lt_of_le_of_lt (minObjective_div_le hd hF ht z) ?_
  rw [minObjective_eq_of_min hz, eval_objective_eq, add_div,
    mul_div_cancel_left₀ _ (show 0 < s from hs).ne']
  exact add_lt_add_left (div_lt_div_of_pos_left (penalty_pos hd hr z) hs hst) _

theorem tendsto_minObjective_div (hd : Odd d) (hF : ∀ z, 0 ≤ eval z F) :
    Tendsto (fun s => minObjective d F s / s) atTop (𝓝 (infVal F)) := by
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro b hb
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    exact hb.trans_le (infVal_le_minObjective_div hd hF hs)
  · intro b hb
    obtain ⟨_, ⟨z, rfl⟩, hzb⟩ := exists_lt_of_csInf_lt (Set.range_nonempty _) hb
    have hlim : Tendsto (fun s : ℝ => eval z (penalty d r) / s + eval z F)
        atTop (𝓝 (eval z F)) := by
      have h : Tendsto (fun s : ℝ => eval z (penalty d r) / s)
          atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
      simpa using h.add (tendsto_const_nhds (x := eval z F))
    filter_upwards [eventually_gt_atTop (0 : ℝ), hlim.eventually_lt_const hzb] with s hs hlt
    exact (minObjective_div_le hd hF hs z).trans_lt hlt

/-- Every intermediate level above the infimum is attained at a stationary
global minimizer, with parameter at least the given starting value. -/
theorem exists_stationary_crossing (hd : Odd d) (hF : ∀ z, 0 ≤ eval z F)
    (hB : 0 < B) (ht : infVal F < t) (hBt : t ≤ minObjective d F B / B) :
    ∃ s ≥ B, ∃ z, stationary d F s z ∧
      eval z (objective d F s) = s * t ∧
      ∀ x, eval z (objective d F s) ≤ eval x (objective d F s) := by
  obtain ⟨b, hb, hbt⟩ := ((eventually_ge_atTop B).and
    ((tendsto_minObjective_div hd hF).eventually_lt_const ht)).exists
  have hc : ContinuousOn (fun s => minObjective d F s / s) (Icc B b) :=
    fun _ hs => (continuousAt_minObjective_div hd hF (hB.trans_le hs.1)).continuousWithinAt
  obtain ⟨s, hs, he⟩ := intermediate_value_Icc' hb hc
    (show t ∈ Icc (minObjective d F b / b) (minObjective d F B / B) from ⟨hbt.le, hBt⟩)
  have hpos := hB.trans_le hs.1
  obtain ⟨z, hz, hm⟩ := exists_stationary_min hd hF hpos
  refine ⟨s, hs.1, z, hz, ?_, hm⟩
  change minObjective d F s / s = t at he
  rw [← minObjective_eq_of_min hm, mul_comm]
  exact (div_eq_iff hpos.ne').mp he

end SignBudget.Pencil
