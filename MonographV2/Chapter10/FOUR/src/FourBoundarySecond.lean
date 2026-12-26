import FourBoundaryClosure
open Polynomial Filter SignBudget Set
open scoped Topology
namespace MF01.FourBoundary
noncomputable section

theorem second_limit_missing (j : Fin 7 → ℝ) (k : Fin 6 → ℝ) {σ : ℝ}
    (hσ : σ ≠ 0) (hk : k 5 ≠ 0) :
    coeffVec (C σ*((inputJ j)^2+inputK k)) ∈ closure (closure attainable \ attainable) := by
  have hc : Continuous fun u : ℝ => coeffVec (trialOutput j k σ (u*k 5) 0) :=
    trial_continuous j k σ (continuous_id.mul_const _) continuous_const
  have ht : Tendsto (fun u : ℝ => coeffVec (trialOutput j k σ (u*k 5) 0))
      (𝓝[>] 0) (𝓝 (coeffVec (trialOutput j k σ (0*k 5) 0))) :=
    hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have evp : ∀ᶠ u : ℝ in 𝓝[>] 0, 0 < u := self_mem_nhdsWithin
  have ev : ∀ᶠ u : ℝ in 𝓝[>] 0, coeffVec (trialOutput j k σ (u*k 5) 0) ∈
      closure attainable \ attainable := by
    filter_upwards [evp] with u hu
    apply trial_limit_missing j k hσ
    have hs : 0 < (k 5)^2 := sq_pos_of_ne_zero hk
    rw [show u*k 5*k 5 = u*(k 5)^2 by ring]
    positivity
  have h := mem_closure_of_tendsto ht ev
  simpa [trialOutput] using h

theorem square_remainder_continuous (j : Fin 7 → ℝ) (k : ℝ → Fin 6 → ℝ) (σ : ℝ)
    (hk : ∀ i, Continuous fun t => k t i) :
    Continuous (fun t => coeffVec (C σ*((inputJ j)^2+inputK (k t)))) := by
  apply continuous_pi
  intro i
  simp only [coeffVec, coeff_C_mul, coeff_add, inputK, Fin.sum_univ_succ, Fin.sum_univ_zero, coeff_add,
    coeff_C_mul, coeff_X_pow]
  fun_prop

theorem second_limit_any_remainder (j : Fin 7 → ℝ) (k : Fin 6 → ℝ) {σ : ℝ}
    (hσ : σ ≠ 0) :
    coeffVec (C σ*((inputJ j)^2+inputK k)) ∈ closure (closure attainable \ attainable) := by
  by_cases hk : k 5 ≠ 0
  · exact second_limit_missing j k hσ hk
  let K (u : ℝ) (i : Fin 6) := if i=5 then u else k i
  have hK0 : K 0 = k := by
    funext i
    by_cases hi : i=5
    · subst i; simpa [K] using (not_ne_iff.mp hk).symm
    · simp [K,hi]
  have hc : Continuous (fun t => coeffVec (C σ*((inputJ j)^2+inputK (K t)))) := by
    apply square_remainder_continuous
    intro i
    unfold K
    split <;> fun_prop
  have ht := hc.continuousAt (x:=0)
  have ht' := ht.tendsto.mono_left (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  have evp : ∀ᶠ u : ℝ in 𝓝[>] 0, 0 < u := self_mem_nhdsWithin
  have ev : ∀ᶠ u : ℝ in 𝓝[>] 0,
      coeffVec (C σ*((inputJ j)^2+inputK (K u))) ∈ closure (closure attainable \ attainable) := by
    filter_upwards [evp] with u hu
    exact second_limit_missing j (K u) hσ (by simpa [K] using hu.ne')
  have h := mem_closure_of_tendsto ht' ev
  simpa [closure_closure,hK0] using h

#print axioms second_limit_missing
#print axioms second_limit_any_remainder
end
end MF01.FourBoundary
