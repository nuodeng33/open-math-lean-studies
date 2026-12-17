module

public import O5Barrier
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

@[expose] public section

/-! Compactness and exact total squared speed for every original trajectory.
The sublevel compactness comes from the shared group-decay objective.
The endpoint conditional below uses an L¹, not an L², velocity hypothesis. -/
open Filter Set Topology MeasureTheory MAIS.Decay MAIS.SelectionRadial MAIS.SelectionEnergy
  MAIS.SelectionPositiveBarrier
namespace MAIS.O5Terminal
noncomputable section
variable {G I : Type} [Group G] [Fintype G] [Fintype I]
variable {rate : ℝ} {p v : ℝ → Params I G}

theorem objective_nonneg (hr : 0 ≤ rate) (x : Params I G) : 0 ≤ objective rate x := by
  change 0 ≤ networkCrossEntropy x.1 x.2.1 x.2.2 + rate * normSq x
  have H : 0 ≤ networkCrossEntropy x.1 x.2.1 x.2.2 := by
    unfold networkCrossEntropy tableMean
    exact div_nonneg (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
      crossEntropy_nonneg _ _) (sq_nonneg _)
  exact add_nonneg H (mul_nonneg hr (normSq_nonneg _))

theorem loss_drop (h : Traj rate p v) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun t => normSq (v t)) volume a b ∧
      (∫ t in a..b, normSq (v t)) = objective rate (p a) - objective rate (p b) :=
  integral_energy_of_integral_velocity rate 0 p v h.1 h.2.1 h.2.2.1 ha hab
    (fun a b ha' _ hab' => h.2.2.2 a b (ha.trans ha'.1) hab')

theorem trajectory_mem_compact (h : Traj rate p v) (hr : 0 < rate) :
    ∃ S : Set (Params I G), IsCompact S ∧ ∀ t, 0 ≤ t → p t ∈ S := by
  refine ⟨{x | objective rate x ≤ objective rate (p 0)},
    isCompact_decayObjective_sublevel hr _, fun t ht => ?_⟩
  have hl := (loss_drop h le_rfl ht).2
  have hh : 0 ≤ ∫ s in (0:ℝ)..t, normSq (v s) :=
    intervalIntegral.integral_nonneg_of_forall ht fun _ => normSq_nonneg _
  change objective rate (p t) ≤ objective rate (p 0)
  linarith

theorem finite_square_speed (h : Traj rate p v) (hr : 0 ≤ rate) :
    IntegrableOn (fun t => normSq (v t)) (Ioi 0) := by
  have ht : Tendsto (fun t : ℝ => max 0 t) atTop atTop :=
    tendsto_atTop_mono (fun t => le_max_right 0 t) tendsto_id
  refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (objective rate (p 0)) 0
    (b:=fun t : ℝ => max 0 t) (fun t => (loss_drop h le_rfl (le_max_left 0 t)).1.1) ht ?_
  refine Eventually.of_forall fun t => ?_
  simp_rw [Real.norm_eq_abs,abs_of_nonneg (normSq_nonneg _)]
  rw [(loss_drop h le_rfl (le_max_left 0 t)).2]
  linarith [objective_nonneg hr (p (max 0 t))]

theorem terminal_of_velocity_L1 (h : Traj rate p v) (hL1 : IntegrableOn v (Ioi 0)) :
    Tendsto p atTop (𝓝 (p 0 + ∫ t in Ioi 0, v t)) := by
  have H := (intervalIntegral_tendsto_integral_Ioi 0 hL1 tendsto_id).const_add (p 0)
  refine H.congr' ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  change p 0 + (∫ x in (0:ℝ)..t, v x) = p t
  rw [h.2.2.2 0 t le_rfl ht]
  abel

private theorem arbitrarily_slow (h : Traj rate p v) (hr : 0 ≤ rate)
    {T e : ℝ} (hT : 0 ≤ T) (he : 0 < e) :
    ∃ t, T < t ∧ normSq (v t) < e ∧ -euclideanCovector (v t) ∈ clarke rate (p t) := by
  by_contra! bad
  let μ := volume.restrict (Ioi T)
  have hM : μ ≤ volume := Measure.restrict_le_self
  have hOpt := ae_mono hM h.2.2.1
  have hR : ∀ᵐ t ∂μ, t ∈ Ioi T := ae_restrict_mem measurableSet_Ioi
  have hSq : Integrable (fun t => normSq (v t)) μ :=
    (finite_square_speed h hr).mono_set (Ioi_subset_Ioi hT)
  have hMass : Integrable (fun _ : ℝ => e) μ := by
    refine hSq.mono' aestronglyMeasurable_const ?_
    filter_upwards [hOpt,hR] with t ht ht'
    rw [Real.norm_eq_abs,abs_of_pos he]
    by_contra! hne
    exact bad t ht' hne (ht (hT.trans_lt ht'))
  haveI : IsFiniteMeasure μ := (integrable_const_iff_isFiniteMeasure he.ne').mp hMass
  have hf : μ univ < ⊤ := measure_lt_top _ _
  simp [μ,Real.volume_Ioi] at hf

theorem compact_slow_sequence (h : Traj rate p v) (hr : 0 < rate) :
    ∃ (t : ℕ → ℝ) (p₀ : Params I G),
      Tendsto t atTop atTop ∧ Tendsto (p ∘ t) atTop (𝓝 p₀) ∧
      Tendsto (fun n => normSq (v (t n))) atTop (𝓝 0) ∧
      ∀ n, -euclideanCovector (v (t n)) ∈ clarke rate (p (t n)) := by
  choose u hu hv hc using fun n : ℕ => arbitrarily_slow h hr.le
    (Nat.cast_nonneg n : (0:ℝ) ≤ n) (by positivity : 0 < 1 / ((n:ℝ)+1))
  have ht : Tendsto u atTop atTop := tendsto_atTop_mono (fun n => (hu n).le) tendsto_natCast_atTop_atTop
  have hv₀ : Tendsto (fun n => normSq (v (u n))) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => normSq_nonneg _) (fun n => (hv n).le)
    exact tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  obtain ⟨S,hS,hmem⟩ := trajectory_mem_compact h hr
  obtain ⟨q,_,φ,hφ,hlim⟩ := hS.tendsto_subseq (x:=p ∘ u) fun n =>
    hmem (u n) ((Nat.cast_nonneg n).trans (hu n).le)
  refine ⟨u ∘ φ,q,ht.comp hφ.tendsto_atTop,?_, hv₀.comp hφ.tendsto_atTop,fun n => hc (φ n)⟩
  simpa only [Function.comp_assoc] using hlim

end
end MAIS.O5Terminal
#print axioms MAIS.O5Terminal.finite_square_speed
#print axioms MAIS.O5Terminal.terminal_of_velocity_L1
#print axioms MAIS.O5Terminal.compact_slow_sequence
