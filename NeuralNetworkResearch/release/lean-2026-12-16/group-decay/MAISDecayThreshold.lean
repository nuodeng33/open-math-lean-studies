import MAISDecayRigidity
import MAISDecayVariational
import MAISDecayCollapse

/-! Threshold and equality cases: one endpoint for the entire statement
of Theorem 1, in the notation and normalization of the reproduction package. -/
namespace MAIS.Decay
noncomputable section
open Filter Topology
variable {G ι : Type*} [Group G] [Fintype G] [Nontrivial G] [Fintype ι] [Nonempty ι]

def HasSignCharacter (G : Type*) [Group G] : Prop :=
  ∃ χ : G → ℝ, (∀ a, χ a = 1 ∨ χ a = -1) ∧ (∀ a b, χ (a*b) = χ a * χ b) ∧
    (∃ a, χ a = -1)

omit [Nontrivial G] in
theorem decayThreshold_eq_universal_iff_sign :
    decayThreshold G = universalBound G ↔ HasSignCharacter G := by
  constructor
  · intro h
    obtain ⟨u,v,w,hN,he⟩ := (decayThreshold_isGreatest (G := G)).1
    rw [h] at he
    obtain ⟨_, _, _, χ, _, _, _, hs, hm, hn, _⟩ :=
      signNeuron_of_sharp hN ((eq_div_iff hN.ne').mp he).symm
    exact ⟨χ, hs, hm, hn⟩
  · rintro ⟨χ, hs, hm, hn⟩
    have h : SignNeuron χ χ (fun a => Real.sqrt 2 * χ a) :=
      ⟨1, 1, 1, χ, zero_lt_one, Or.inl rfl, Or.inl rfl, hs, hm, hn, by simp⟩
    exact decayThreshold_eq_universal_iff_index_two.mpr h.index_two

open private MAIS.Decay.coordinate_sq_le_networkSqNorm from MAISDecayObjective

theorem IsClarkeFlow.tendsto_zero {x v : ℝ → Weights ι G} {rate : ℝ}
    (h : IsClarkeFlow rate x v) (hr : decayThreshold G ≤ rate) :
    Tendsto x atTop (𝓝 0) := by
  have hu := h.collapse hr
  have hl := hu.neg
  rw [neg_zero] at hl
  have coord (f : ℝ → ℝ) (hf : ∀ t, (f t)^2 ≤ sizeSq (x t)) : Tendsto f atTop (𝓝 0) := by
    have hb (t : ℝ) : |f t| ≤ Real.sqrt (sizeSq (x t)) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (hf t)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl hu
      (fun t => (abs_le.mp (hb t)).1) (fun t => (abs_le.mp (hb t)).2)
  have hc (t : ℝ) (i : ι) (a : G) :=
    MAIS.Decay.coordinate_sq_le_networkSqNorm (x t).1 (x t).2.1 (x t).2.2 i a
  have h1 : Tendsto (fun t => (x t).1) atTop (𝓝 0) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun a =>
      coord _ (fun t => (hc t i a).1)
  have h2 : Tendsto (fun t => (x t).2.1) atTop (𝓝 0) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun a =>
      coord _ (fun t => (hc t i a).2.1)
  have h3 : Tendsto (fun t => (x t).2.2) atTop (𝓝 0) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun a =>
      coord _ (fun t => (hc t i a).2.2)
  exact h1.prodMk_nhds (h2.prodMk_nhds h3)

/-- Theorem 1. The max in (1) is written with value twice Λ; both unit
sphere maxima and the exact objective and flow conclusions are included. -/
theorem group_decay_threshold (G ι : Type*) [Group G] [Fintype G] [Nontrivial G]
    [Fintype ι] [Nonempty ι] (rate : ℝ) (hr : 0 < rate) :
    0 < decayThreshold G ∧
    IsGreatest {r : ℝ | ∃ u v w : G → ℝ,
      parameterSqNorm u v w = 1 ∧ r = correlation u v w} (decayThreshold G) ∧
    IsGreatest {r : ℝ | ∃ u v w : ι → G → ℝ,
      networkSqNorm u v w = 1 ∧ r = networkCorrelation u v w} (decayThreshold G) ∧
    IsGreatest {r : ℝ | ∃ u v : G → ℝ, 0 < sqNorm u + sqNorm v ∧
      r = Real.sqrt (sqNorm (center (fiberProfile u v))) / Real.sqrt (sqNorm u + sqNorm v)}
      (2 * decayThreshold G) ∧
    decayThreshold G ≤ universalBound G ∧
    (decayThreshold G ≤ rate →
      (∀ y : Weights ι G, y ≠ 0 → energy rate (0 : Weights ι G) < energy rate y) ∧
      (∀ x v : ℝ → Weights ι G, IsClarkeFlow rate x v → Tendsto x atTop (𝓝 0))) ∧
    (decayThreshold G < rate →
      ∀ x v : ℝ → Weights ι G, IsClarkeFlow rate x v → ∀ t, 0 ≤ t →
      Real.sqrt (sizeSq (x t)) ≤ Real.sqrt (sizeSq (x 0)) *
        Real.exp (-2 * (rate - decayThreshold G) * t)) ∧
    (rate < decayThreshold G →
      ¬ IsLocalMin (energy (ι := ι) (G := G) rate) 0 ∧
      ∃ y : Weights ι G, y ≠ 0 ∧ ∀ z : Weights ι G, energy rate y ≤ energy rate z) ∧
    (decayThreshold G = universalBound G ↔ HasSignCharacter G) ∧
    (decayThreshold G = universalBound G ↔ ∃ H : Subgroup G, H.index = 2) ∧
    (∀ u v w : ι → G → ℝ, networkCorrelation u v w = universalBound G * networkSqNorm u v w ↔
      ∀ i, (u i = 0 ∧ v i = 0 ∧ w i = 0) ∨ SignNeuron (u i) (v i) (w i)) := by
  refine ⟨decayThreshold_pos, decayThreshold_unit_sphere, decayThreshold_network_sphere,
    decayThreshold_variational, decayThreshold_le_universal, ?_,
    fun _ _ _ h _ ht => h.exponential ht, ?_, decayThreshold_eq_universal_iff_sign,
    decayThreshold_eq_universal_iff_index_two, network_sharp_iff⟩
  · intro hc
    refine ⟨fun y hy => ?_, fun _ _ h => h.tendsto_zero hc⟩
    apply decayObjective_exact_threshold_unique hr hc y.1 y.2.1 y.2.2
    by_contra! hz
    exact hy (Prod.ext hz.1 (Prod.ext hz.2.1 hz.2.2))
  · intro hc
    refine ⟨fun hm => hc.not_ge ((decayObjective_local_threshold (G:=G) (ι:=ι) rate).mp hm), ?_⟩
    obtain ⟨u,v,w,hn,hmin⟩ := decayObjective_subcritical_minimizer (ι := ι) hr hc
    refine ⟨(u,v,w), ?_, fun z => hmin z.1 z.2.1 z.2.2⟩
    intro hz
    have hh : u = 0 ∧ v = 0 ∧ w = 0 := by simpa using hz
    exact hn.elim (· hh.1) (fun h => h.elim (· hh.2.1) (· hh.2.2))

#print axioms group_decay_threshold
end
end MAIS.Decay
