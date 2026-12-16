import ParitySingleSame

/-! Translate the periodic alternative to exactly the two actual masks;
the equal-mask option is discarded by the existing a.e. fixed-mask result. -/
noncomputable section
namespace MAIS.CoinLine.Parity.SingleTail
open Finset Mixed Filter Real MeasureTheory
open scoped Topology
attribute [local irreducible] live

theorem eventually_fixed_of_equal_phase {Y : ℕ → State} {M : Finset Site}
    (h : ∀ᶠ n in atTop, live L (u (Y (2*n))) = M ∧ live L (u (Y (2*n+1))) = M) :
    ∀ᶠ n in atTop, live L (u (Y n)) = M := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  refine eventually_atTop.mpr ⟨2*N,fun n hn => ?_⟩
  obtain ⟨k,hk,h⟩ : ∃ k ≥ N, n=2*k ∨ n=2*k+1 := ⟨n/2,by omega,by omega⟩
  rcases h with rfl|rfl
  · exact (hN k hk).1
  · exact (hN k hk).2

def PhaseSingleMasks (Y : ℕ → State) (U : Hidden) (t : Site) : Prop :=
  (∀ᶠ n in atTop, live L (u (Y (2*n))) = live L U ∧
    live L (u (Y (2*n+1))) = insert t (live L U)) ∨
  (∀ᶠ n in atTop, live L (u (Y (2*n))) = insert t (live L U) ∧
    live L (u (Y (2*n+1))) = live L U)

theorem phaseSingleMasks_of_not_fixed {Y : ℕ → State} {U : Hidden} {t : Site}
    (hu : Tendsto (fun n => u (Y n)) atTop (𝓝 U))
    (ht : g U t = 0) (huniq : ∀ i, i ≠ t → g U i ≠ 0)
    (hn : ¬ ∃ M, ∀ᶠ n in atTop, live L (u (Y n)) = M)
    (hp : PhaseMasks Y) : PhaseSingleMasks Y U t := by
  obtain ⟨M,hM⟩ := hp
  have hup := unique_tie_two_masks hu ht huniq
  have hup0 := (parity_time 0).eventually hup
  have hup1 := (parity_time 1).eventually hup
  obtain ⟨n,⟨h0,h1⟩,h2,h3⟩ := (hM.and (hup0.and hup1)).exists
  simp only [add_zero] at h2
  rw [h0] at h2
  rw [h1] at h3
  rcases h2 with he|he <;> rcases h3 with ho|ho
  · rw [he,ho] at hM
    exact (hn ⟨_,eventually_fixed_of_equal_phase hM⟩).elim
  · rw [he,ho] at hM
    exact Or.inl hM
  · rw [he,ho] at hM
    exact Or.inr hM
  · rw [he,ho] at hM
    exact (hn ⟨_,eventually_fixed_of_equal_phase hM⟩).elim

attribute [local instance] netHaar in
theorem ae_same_neutral_or_exact_two_period {η : ℝ} (he : 0 < η) (he' : η ≤ ηA) :
    ∀ᵐ S : State ∂volume, ∀ U, VisibleEnd η S U → energy (unpack S) ≤ 47/η →
      ∀ t : Site, g U t = 0 → (∀ j, j ≠ t → g U j ≠ 0) →
      ((0 < normal (live L U) t ∧ 0 < normal (insert t (live L U)) t) ∨
        (normal (live L U) t < 0 ∧ normal (insert t (live L U)) t < 0)) →
      ((2-limitQ η U)^2 ≤ 16000000*η^2 ∨ PhaseSingleMasks (fun n => Z η n S) U t) := by
  filter_upwards [ae_same_nonperiodic_confined he he',no_frozen_endpoint he] with S hs hf U hv hE t ht huniq hsig
  obtain ⟨_,_,_,ha,hu⟩ := hv.1
  obtain ⟨i,_,hi⟩ := hv.2.2.2.2.2.2.2.2 hE
  exact (hs U hv t ht huniq hsig).imp_right
    (phaseSingleMasks_of_not_fixed hu ht huniq (hf U ha hu ⟨i,hi⟩))

#print axioms ae_same_neutral_or_exact_two_period
end MAIS.CoinLine.Parity.SingleTail
