import ParitySurvivor

/-! Appendix A, equation (A.2) at the main parameters. No AC assumption. -/
noncomputable section
namespace MAIS.CoinLine.Parity
open Mixed MeasureTheory Filter Set
open scoped Topology

def strictEvent (η : ℝ) : Set State := {S | fixedStrict (fun n => Z η n S)}
def lastingHit (η : ℝ) : Set State := {S | ∀ᶠ n in atTop, S ∈ hit η n}

theorem measurable_eventual {A : ℕ → Set State} (h : ∀ k, MeasurableSet (A k)) :
    MeasurableSet {S | ∀ᶠ n in atTop, S ∈ A n} := by
  have he : {S | ∀ᶠ n in atTop, S ∈ A n} = ⋃ k : ℕ, ⋂ n ≥ k, A n := by
    ext S
    simp [eventually_atTop]
  rw [he]
  exact MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun n =>
    MeasurableSet.iInter fun _ => h n

theorem strict_measurable (η : ℝ) : MeasurableSet (strictEvent η) := by
  have hm (n : ℕ) : Measurable (fun S => a (Z η n S)) :=
    ((measurable_pi_apply (0 : Fin 1)).comp (evolve_m 1 L eps η n)).fst
  exact (measurable_eventual (A:=fun n => {S | 0 < a (Z η n S)})
    (fun n => measurableSet_lt measurable_const (hm n))).union
    (measurable_eventual (A:=fun n => {S | a (Z η n S) < 0})
    (fun n => measurableSet_lt (hm n) measurable_const))

theorem physical_motion (η : ℝ) (S : State) : motion η (fun n => Z η n S) := fun _ => rfl

theorem strict_fixed {η : ℝ} (he : 0 < η) (he' : η ≤ ηA) {S : State}
    (hS : S ∈ strictEvent η) : (∀ᶠ n in atTop, S ∈ hit η n) ∨
                                (∀ᶠ n in atTop, S ∉ hit η n) :=
  fixed_sign_fixed he he' (physical_motion η S) hS

theorem strict_phase_identical {η : ℝ} (he : 0 < η) (he' : η ≤ ηA) (δ : ℕ) :
    strictEvent η ∩ phase η δ = strictEvent η ∩ lastingHit η := by
  ext S
  apply and_congr_right
  intro hS
  have ht : Tendsto (fun n : ℕ => 2*n + δ) atTop atTop :=
    tendsto_atTop.2 fun b => eventually_atTop.2 ⟨b,fun n hn => by omega⟩
  refine ⟨fun h => ?_,fun h => ht.eventually h⟩
  rcases strict_fixed he he' hS with ha|hb
  · exact ha
  · obtain ⟨_,hn,hny⟩ := ((ht.eventually hb).and h).exists
    exact (hn hny).elim

theorem appendix_A2 {η : ℝ} (he : 0 < η) (he' : η ≤ ηA)
    (μ : Measure State) [IsFiniteMeasure μ] :
    Tendsto (fun n => μ.real (strictEvent η ∩ hit η n)) atTop
      (𝓝 (μ.real (strictEvent η ∩ lastingHit η))) := by
  apply measure_limit _ (fun n => (strict_measurable η).inter (measurable_hit η n))
    ((strict_measurable η).inter (measurable_eventual (measurable_hit η)))
  apply Eventually.of_forall
  intro S
  by_cases hS : S ∈ strictEvent η
  · rcases strict_fixed he he' hS with h|h
    · exact h.mono fun n hn => iff_of_true ⟨hS,hn⟩ ⟨hS,h⟩
    · have hn : S ∉ lastingHit η := by
        intro hp
        obtain ⟨_,a',b'⟩ := (h.and hp).exists
        exact a' b'
      exact h.mono fun n hny => iff_of_false (fun h => hny h.2) (fun h => hn h.2)
  exact Eventually.of_forall fun n => iff_of_false (fun h => hS h.1) (fun h => hS h.1)

end MAIS.CoinLine.Parity
