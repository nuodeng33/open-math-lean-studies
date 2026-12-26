import FourSquareMatch
open Polynomial Filter SignBudget Set
open scoped Topology
namespace MF01.FourBoundary
noncomputable section

theorem degree12_nonzero_boundary (p : Poly) (hp : p.natDegree ≤ 12)
    (hn : p.coeff 12 ≠ 0) :
    coeffVec p ∈ closure (closure attainable \ attainable) := by
  rcases lt_or_gt_of_ne hn with h|h
  · have h' : 0 < (-p).coeff 12 := by simpa using h
    have hp' : (-p).natDegree ≤ 12 := by simpa using hp
    obtain ⟨j,k,hpEq⟩ := square_match_positive (-p) hp' h'
    have eq : p = C (-1) *((inputJ j)^2+inputK k) := by rw [← hpEq]; simp
    rw [eq]
    exact second_limit_any_remainder j k (by norm_num)
  · obtain ⟨j,k,hpEq⟩ := square_match_positive p hp h
    rw [hpEq]
    simpa using second_limit_any_remainder j k (σ:=1) one_ne_zero

theorem all_degree12_boundary (p : Poly) (hp : p.natDegree ≤ 12) :
    coeffVec p ∈ closure (closure attainable \ attainable) := by
  by_cases hn : p.coeff 12 ≠ 0
  · exact degree12_nonzero_boundary p hp hn
  have hz : p.coeff 12=0 := not_ne_iff.mp hn
  let P (t : ℝ) : Poly := p+C t*X^12
  have hc : Continuous fun t : ℝ => coeffVec (P t) := by
    apply continuous_pi
    intro i
    simp only [coeffVec,P,coeff_add,coeff_C_mul,coeff_X_pow]
    fun_prop
  have ht : Tendsto (fun t => coeffVec (P t)) (𝓝[>] 0) (𝓝 (coeffVec (P 0))) :=
    hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have evp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have ev : ∀ᶠ t : ℝ in 𝓝[>] 0, coeffVec (P t) ∈ closure (closure attainable \ attainable) := by
    filter_upwards [evp] with t h
    apply degree12_nonzero_boundary
    · apply (natDegree_add_le _ _).trans
      exact max_le hp ((natDegree_C_mul_le _ _).trans (by simp))
    · simpa [P,coeff_add,coeff_C_mul,coeff_X_pow,hz] using h.ne'
  have h := mem_closure_of_tendsto ht ev
  simpa [P,closure_closure] using h

theorem no_degree12_relative_neighborhood (p : Poly) (hp : p.natDegree ≤ 12) :
    ¬ ∃ U : Set (Fin 17 → ℝ), IsOpen U ∧ coeffVec p ∈ U ∧
      U ∩ closure attainable ⊆ attainable := by
  intro ⟨U,hU,hpU,hs⟩
  obtain ⟨q,hqU,hq⟩ := mem_closure_iff.mp (all_degree12_boundary p hp) U hU hpU
  exact hq.2 (hs ⟨hqU,hq.1⟩)

theorem no_lower_raw_lift_open {p : Poly} (hp : Feasible 4 p) (hl : p.coeff 16 = 0) :
    ¬ ∃ U : Set (Fin 17 → ℝ), IsOpen U ∧ coeffVec p ∈ U ∧
      U ∩ closure attainable ⊆ attainable := by
  have hd : p.natDegree ≤ 12 := by
    rcases original_four_degree_gap hp with h|h
    · exact h
    · have hne : p ≠ 0 := by intro h0; simp [h0] at h
      -- leading coefficient of a nonzero polynomial cannot vanish.
      have hc : p.coeff p.natDegree ≠ 0 := by
        rw [coeff_natDegree]
        exact leadingCoeff_ne_zero.mpr hne
      rw [h,hl] at hc
      contradiction
  exact no_degree12_relative_neighborhood p hd

#print axioms all_degree12_boundary
#print axioms no_degree12_relative_neighborhood
#print axioms no_lower_raw_lift_open
end
end MF01.FourBoundary
