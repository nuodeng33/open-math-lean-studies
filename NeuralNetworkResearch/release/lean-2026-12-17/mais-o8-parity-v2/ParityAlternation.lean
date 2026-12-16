import ParityTied
import ParityScalar

/-! §1. Here we reduce the existence part to actual endpoint obligations,
    without the unique-ray assumption or either quantitative area lemma. -/
namespace MAIS.CoinLine.Parity
open Mixed Finset Filter MeasureTheory
open scoped Topology

def Alternates (Y : ℕ → State) :=
  ∀ᶠ n in atTop, (0 < a (Y (n+1)) ↔ ¬ 0 < a (Y n))

def Reverses (Y : ℕ → State) :=
  ∀ k : ℕ, ∃ n ≥ k, (0 < a (Y (n+1)) ↔ ¬ 0 < a (Y n))

def PhaseFixed (Y : ℕ → State) (δ : ℕ) :=
  (∀ᶠ n in atTop, 0 < f (Y (2*n+δ)) (probe L)) ∨
  (∀ᶠ n in atTop, ¬ 0 < f (Y (2*n+δ)) (probe L))

theorem not_reversing {Y : ℕ → State} (ha : ∀ n, a (Y n) ≠ 0)
    (h : ¬ Reverses Y) : fixedStrict Y := by
  unfold Reverses at h
  obtain ⟨k,hk'⟩ := not_forall.mp h
  have hk (n : ℕ) (hn : k ≤ n) : ¬ (0 < a (Y (n+1)) ↔ ¬ 0 < a (Y n)) := fun h => hk' ⟨n,hn,h⟩
  have hp : ∀ᶠ n in atTop, 0 < a (Y n) → 0 < a (Y (n+1)) := by
    filter_upwards [eventually_ge_atTop k] with n hn hn'
    by_contra h'
    exact hk n hn (iff_of_false h' (not_not.mpr hn'))
  exact (sign_persistence hp).imp_right fun h =>
    h.mono fun n hn => lt_of_le_of_ne (le_of_not_gt hn) (ha n)

theorem parity_time (δ : ℕ) : Tendsto (fun n : ℕ => 2*n+δ) atTop atTop :=
  tendsto_atTop_mono (fun k => show k ≤ 2*k+δ by omega) tendsto_id

theorem alternating_phase {Y : ℕ → State} (ha : Alternates Y) (δ : ℕ) :
    (∀ᶠ n in atTop, 0 < a (Y (2*n+δ))) ∨ (∀ᶠ n in atTop, ¬ 0 < a (Y (2*n+δ))) := by
  apply sign_persistence
  obtain ⟨k,hk⟩ := eventually_atTop.mp ha
  filter_upwards [eventually_ge_atTop k] with n hn h
  rw [show 2*(n+1)+δ=2*n+δ+1+1 by omega,hk (2*n+δ+1) (by omega),hk (2*n+δ) (by omega)]
  exact not_not.mpr h

theorem reversing_phase {Y : ℕ → State} {U : Hidden} (δ : ℕ)
    (hu : Tendsto (fun n => u (Y n)) atTop (𝓝 U))
    (hw : gate U (probe L) ≠ 0) (h : Alternates Y) : PhaseFixed Y δ := by
  have ht : Tendsto (fun n => w (Y n)) atTop (𝓝 (gate U (probe L))) :=
    (show Continuous (fun r => gate r (probe L)) by unfold gate; fun_prop).continuousAt.tendsto.comp hu
  rcases lt_or_gt_of_ne hw with hn|hp
  · right
    filter_upwards [(parity_time δ).eventually (ht.eventually (gt_mem_nhds hn))] with n h
    rw [f,Fin.sum_univ_one]
    change ¬0 < a (Y (2*n+δ)) * max (w (Y (2*n+δ))) 0
    rw [max_eq_right (le_of_lt h),mul_zero]
    exact lt_irrefl _
  have hp' := (parity_time δ).eventually (ht.eventually (lt_mem_nhds hp))
  rcases alternating_phase h δ with ha|ha
  · left
    filter_upwards [ha,hp'] with n hna hnw
    exact (probe_iff hna).mpr hnw
  · right
    filter_upwards [ha] with n hn
    rw [not_lt,f,Fin.sum_univ_one]
    exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hn) (le_max_right _ _)

/-- The exact remaining input in this reduction. The step, event and
    Lebesgue null quantifier are fixed before considering the scales. -/
def EndpointInput (η : ℝ) : Prop :=
  ∀ᵐ S : State ∂volume, let Y := fun n => Z η n S; 
    Reverses Y → Alternates Y ∧ Tendsto (fun n => a (Y n)) atTop (𝓝 0) ∧
      (¬ ∃ M, ∀ᶠ n in atTop, live L (u (Y n)) = M) ∧
      ∃ U, Tendsto (fun n => u (Y n)) atTop (𝓝 U) ∧ ∃ i : Site, 0 < g U i

theorem clean_readouts (η : ℝ) : ∀ᵐ S : State ∂volume, ∀ n, a (Z η n S) ≠ 0 := by
  apply ae_all_iff.mpr
  intro n
  have hx := mixed_ac L eps η (m:=1) (Measure.AbsolutelyContinuous.refl volume) n
  have hm := ae_of_ae_map (μ:=volume) (evolve_m 1 L eps η n).aemeasurable
    ((ae_clean 1 (probe L)).filter_mono hx.ae_le)
  exact hm.mono fun S h => (h.1 0).1

theorem settles_of_endpoint {η : ℝ} (he : 0 < η) (he' : η ≤ ηA)
    (h : EndpointInput η) (δ : ℕ) : settles η δ := by
  filter_upwards [h,clean_readouts η] with S hS h0
  let Y := fun n => Z η n S
  change PhaseFixed Y δ
  by_cases hr : Reverses Y
  · obtain ⟨halt,ha,hm,U,hu,hl⟩ := hS hr
    have hw := endpoint_probe_ne (finite_balance he (physical_motion η S) ha hu)
      (recurrent_tie hu hm) hl
    exact reversing_phase δ hu hw halt
  · exact (fixed_sign_fixed he he' (physical_motion η S) (not_reversing h0 hr)).imp
      ((parity_time δ).eventually) ((parity_time δ).eventually)

theorem limits_of_endpoint {η : ℝ} (he : 0 < η) (he' : η ≤ ηA)
    (h : EndpointInput η) {σ : ℝ} (hσ : 0 < σ) :
    Tendsto (fun k => q η σ (2*k)) atTop (𝓝 (limitMass η σ 0)) ∧
    Tendsto (fun k => q η σ (2*k+1)) atTop (𝓝 (limitMass η σ 1)) :=
  parity_both η (settles_of_endpoint he he' h 0) (settles_of_endpoint he he' h 1) hσ

end MAIS.CoinLine.Parity
