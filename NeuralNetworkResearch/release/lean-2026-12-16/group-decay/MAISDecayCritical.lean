import MAISDecayCollapse

/-! A support-line proof of the critical upper rate, avoiding a simultaneous
Taylor estimate or any differentiability assumption on a trajectory. -/
namespace MAIS.Decay
noncomputable section
open Filter Topology Set
variable {G ι : Type*} [Group G] [Fintype G] [Fintype ι]

private def fuel (z : G → ℝ) :=
  (∑ c, (Real.exp (z c) - Real.exp (mean z)) * (z c - mean z)) /
    ∑ c, Real.exp (z c)

omit [Group G] in
private theorem fuel_term (m x : ℝ) :
    0 ≤ (Real.exp x - Real.exp m) * (x-m) := by
  rcases le_total x m with h|h
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr h))
      (sub_nonpos.mpr h)
  · exact mul_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr h)) (sub_nonneg.mpr h)

omit [Group G] in
private theorem fuel_nonneg (z : G → ℝ) : 0 ≤ fuel z :=
  div_nonneg (Finset.sum_nonneg fun _ _ => fuel_term _ _)
    (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)

open private MAIS.Decay.objective_center_sum MAIS.Decay.tableMean_const
  MAIS.Decay.tableMean_lt MAIS.Decay.tableMean_sub from MAISDecayObjective

private theorem radialCE_eq_fuel (z : G → ℝ) (i : G) :
    radialCE z i = fuel z - center z i := by
  have hs : 0 < ∑ c, Real.exp (z c) := Finset.sum_pos (fun _ _ => Real.exp_pos _)
    Finset.univ_nonempty
  have hc : (∑ c, (z c - mean z)) = 0 := MAIS.Decay.objective_center_sum z
  have hn : (∑ c, (Real.exp (z c) - Real.exp (mean z)) * (z c - mean z)) =
      (∑ c, Real.exp (z c) * z c) - (∑ c, Real.exp (z c)) * mean z := by
    simp only [sub_mul]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hc, mul_zero, sub_zero]
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  unfold radialCE fuel center
  rw [hn, sub_div, mul_div_cancel_left₀ _ hs.ne']
  ring

/-- Keep just the maximum logit in the numerator. Thus a single large centered
correct-label logit yields a quantitative lower bound for this entire row. -/
private theorem fuel_lower (z : G → ℝ) (i : G) {t : ℝ} (ht : 0 ≤ t)
    (hi : t ≤ center z i) :
    t^2 / (Fintype.card G * (1+t)) ≤ fuel z := by
  obtain ⟨m, _, hm⟩ := Finset.exists_max_image Finset.univ z Finset.univ_nonempty
  have hM : t ≤ z m - mean z := hi.trans (sub_le_sub (hm i (Finset.mem_univ i)) le_rfl)
  have had : (1+t) * Real.exp (mean z) ≤ Real.exp (z m) := by
    rw [add_comm 1]
    refine (mul_le_mul_of_nonneg_right (Real.add_one_le_exp t) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith only [hM]
  have hsub : 0 ≤ Real.exp (z m) - Real.exp (mean z) :=
    sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith only [hM, ht]))
  have hs : (∑ c, Real.exp (z c)) ≤ (Fintype.card G:ℝ) * Real.exp (z m) := by
    simpa using Finset.sum_le_sum (s := Finset.univ)
      (fun c hc => Real.exp_le_exp.mpr (hm c hc))
  have hn : (Real.exp (z m) - Real.exp (mean z)) * t ≤
      ∑ c, (Real.exp (z c) - Real.exp (mean z)) * (z c - mean z) :=
    (mul_le_mul_of_nonneg_left hM hsub).trans (Finset.single_le_sum
      (f := fun c => (Real.exp (z c) - Real.exp (mean z)) * (z c - mean z))
      (fun _ _ => fuel_term _ _) (Finset.mem_univ m))
  have hg : (0:ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  unfold fuel
  apply (div_le_div_iff₀ (by positivity) (Finset.sum_pos (fun _ _ => Real.exp_pos _)
    Finset.univ_nonempty)).mpr
  refine (mul_le_mul_of_nonneg_left hs (sq_nonneg t)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hn (by positivity))
  linarith only [mul_le_mul_of_nonneg_right had (mul_nonneg hg.le ht)]

private theorem radial_fuel (x : Weights ι G) (r : ℝ) :
    radialPair r x = 2 * (tableMean (fun a b =>
      fuel (networkLogits x.1 x.2.1 x.2.2 a b)) -
        networkCorrelation x.1 x.2.1 x.2.2 + r * sizeSq x) := by
  simp only [radialPair, radialCE_eq_fuel, MAIS.Decay.tableMean_sub,
    network_correlation_eq_centered_logits]
  rfl

private theorem table_fuel (z : G → G → G → ℝ) {t : ℝ} (ht : 0 ≤ t)
    (h : t ≤ tableMean (fun a b => center (z a b) (a*b))) :
    t^2 / (Fintype.card G * (1+t)) / (Fintype.card G:ℝ)^2 ≤
      tableMean (fun a b => fuel (z a b)) := by
  have hey : ∃ a b, t ≤ center (z a b) (a*b) := by
    by_contra! hn
    have hlt := MAIS.Decay.tableMean_lt (fun a b => (hn a b).le) ⟨1, 1, hn 1 1⟩
    rw [MAIS.Decay.tableMean_const] at hlt
    exact h.not_gt hlt
  obtain ⟨a,b,hab⟩ := hey
  unfold tableMean
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  have h1 := Finset.single_le_sum (s := Finset.univ) (f := fun j => fuel (z a j))
    (fun _ _ => fuel_nonneg _) (Finset.mem_univ b)
  have h2 := Finset.single_le_sum (s := Finset.univ) (f := fun i => ∑ j, fuel (z i j))
    (fun _ _ => Finset.sum_nonneg fun _ _ => fuel_nonneg _) (Finset.mem_univ a)
  exact (fuel_lower _ _ ht hab).trans (h1.trans h2)

variable [Nontrivial G] [Nonempty ι]

/-- A uniform estimate on each ball. Either correlation loses at least
half the penalty or some correct-label logit has that much centered signal. -/
theorem critical_radial_coercive (G ι : Type*) [Group G] [Fintype G] [Nontrivial G]
    [Fintype ι] [Nonempty ι] (R : ℝ) (hR : 0 ≤ R) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : Weights ι G, sizeSq x ≤ R →
      c * sizeSq x ^ 2 ≤ radialPair (decayThreshold G) x := by
  let L := decayThreshold G / 2
  let n : ℝ := Fintype.card G
  have hL : 0 < L := half_pos decayThreshold_pos
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  let c := min (L / (1 + R)) (L^2 / (n * (1+L*R)) / n^2)
  refine ⟨c, by unfold c; positivity, ?_⟩
  intro x hx
  let Z := networkLogits x.1 x.2.1 x.2.2
  let C := networkCorrelation x.1 x.2.1 x.2.2
  let F := tableMean (fun a b => fuel (Z a b))
  have hF : 0 ≤ F := by
    unfold F tableMean
    exact div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      fuel_nonneg _) (sq_nonneg _)
  have hS := sizeSq_nonneg x
  have hC : C ≤ decayThreshold G * sizeSq x :=
    (network_bound_iff _).2 ((decayThreshold_le_iff_single_bound _).1 le_rfl) _ _ _
  rw [radial_fuel]
  change c * sizeSq x ^ 2 ≤ 2 * (F - C + decayThreshold G * sizeSq x)
  rcases le_total C (L * sizeSq x) with h|h
  · have upper : c * sizeSq x ^ 2 ≤ L * sizeSq x := by
      apply le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      have h1 := mul_le_mul_of_nonneg_left (show sizeSq x ≤ 1+R by linarith)
        (mul_nonneg hL.le hS)
      linarith only [h1]
    unfold L at h upper
    linarith only [upper, h, hC, hF]
  · have hh : L * sizeSq x ≤ tableMean (fun a b => center (Z a b) (a*b)) := by
      unfold C at h
      rw [network_correlation_eq_centered_logits] at h
      exact h
    have upper : c * sizeSq x ^ 2 ≤ F := by
      apply le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))
      refine le_trans ?_ (table_fuel Z (mul_nonneg hL.le hS) hh)
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, mul_pow]
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      apply div_le_div_of_nonneg_left (by positivity)
      · change 0 < n * (1+L*sizeSq x)
        positivity
      · exact mul_le_mul_of_nonneg_left
          (add_le_add le_rfl (mul_le_mul_of_nonneg_left hx hL.le)) hn.le
    linarith only [upper, hC, hF]


/-- The critical upper rate of Theorem 2, for every complete trajectory
and every nonnegative time, with an explicit choice of numerator. -/
theorem IsClarkeFlow.critical_rate {x v : ℝ → Weights ι G}
    (h : IsClarkeFlow (decayThreshold G) x v) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t →
      Real.sqrt (sizeSq (x t)) ≤ C / Real.sqrt (1+t) := by
  have hs := sizeSq_nonneg (x 0)
  obtain ⟨c, hc, hlow⟩ := critical_radial_coercive G ι _ hs
  refine ⟨Real.sqrt (sizeSq (x 0) + 1/(2*c)), by positivity, ?_⟩
  intro t ht
  have hbound (s : ℝ) (hs : 0 ≤ s) : sizeSq (x s) ≤ sizeSq (x 0) :=
    h.antitone le_rfl (left_mem_Ici (a := (0:ℝ))) hs hs
  rcases (sizeSq_nonneg (x t)).eq_or_lt with hz|hpos
  · rw [← hz, Real.sqrt_zero]
    positivity
  have hstrict (s : ℝ) (hs : s ∈ Icc 0 t) : 0 < sizeSq (x s) :=
    hpos.trans_le (h.antitone le_rfl hs.1 ht hs.2)
  have H : MonotoneOn (fun s => (sizeSq (x s))⁻¹ - 2*c*s) (Icc 0 t) := by
    have hcont := ((sizeSq_continuous.comp_continuousOn h.cont).mono Icc_subset_Ici_self).inv₀
      (fun s hs => (hstrict s hs).ne')
    apply monotoneOn_of_hasDerivWithinAt_nonneg
      (f' := fun s => -(-2 * radialPair (decayThreshold G) (x s)) / sizeSq (x s)^2 - 2*c)
      (convex_Icc _ _) (hcont.sub (continuous_const.mul continuous_id).continuousOn)
    · intro s hs
      have hz := (hstrict s (interior_subset hs)).ne'
      rw [interior_Icc] at hs
      have hd : HasDerivAt (fun z : ℝ => 2*c*z) (2*c) s := by
        simpa using (hasDerivAt_id s).const_mul (2*c)
      exact (((h.squared_deriv hs.1).fun_inv hz).sub hd).hasDerivWithinAt
    · intro s hss
      have hsi := interior_subset hss
      apply sub_nonneg.mpr
      apply (le_div_iff₀ (pow_pos (hstrict s hsi) 2)).mpr
      linarith only [hlow (x s) (hbound s hsi.1)]
  have hi := H (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
  have hi' : 2*c*t ≤ (sizeSq (x t))⁻¹ := by
    linarith only [hi, inv_nonneg.mpr hs]
  rw [← one_div, le_div_iff₀ hpos] at hi'
  have hst : sizeSq (x t)*t ≤ 1/(2*c) := by
    apply (le_div_iff₀ (by positivity)).mpr
    linarith only [hi']
  rw [← Real.sqrt_div (by positivity)]
  apply Real.sqrt_le_sqrt
  apply (le_div_iff₀ (by positivity)).mpr
  linarith only [hbound t ht, hst]

#print axioms critical_radial_coercive
#print axioms IsClarkeFlow.critical_rate
end
end MAIS.Decay
