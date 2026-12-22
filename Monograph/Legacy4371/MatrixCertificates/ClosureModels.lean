module

public import MatrixCertificates.Degree31AmbientClosure
public import MatrixCertificates.Degree32SevenCost
public import MatrixCertificates.DegreeSixAlgebraic

/-! Track the approximating degree explicitly and relate the budget-six
decision to a closed cube of exact cost-seven targets. -/

public section

namespace MultiplicationBudget
open Polynomial FullRealClosure

theorem no_same_degree_approximants_31 : Upper.coefficientOutputs 31 = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro _ ⟨p,n,hn,prog,deg,_⟩
  exact no_degree_31_at_most_six hn inputs_degree_le_one prog deg

/-- For one and the same target, exact cost, same-degree closure, closure
by degree-32 programs, and both ambient closures in all 65 coefficients. -/
theorem degree31_comparison (p : ℝ[X]) (hp : p.natDegree = 31) :
    (Computes (inputs ℝ) 7 p ∧ ∀ n, Computes (inputs ℝ) n p → 7 ≤ n) ∧
    (fun i : Fin 32 => p.coeff i) ∉ closure (Upper.coefficientOutputs 31) ∧
    Degree31Border.coords p ∈ closure (Upper.coefficientOutputs 32) ∧
    FullRealClosure.coeffs p ∈ closure outputs ∧ FullRealClosure.coeffs p ∈ zariskiClosure outputs := by
  obtain ⟨cost, border⟩ := degree31_cost_and_ambient_closure p hp
  exact ⟨cost, by simp [no_same_degree_approximants_31], border, degree31_mem_both p hp⟩

namespace Degree32Cost

/-- A rational witness can be shrunk to a closed cube on which every
leading coefficient stays nonzero and every minimum is exactly seven. -/
theorem dSix_eq_30_iff_closed_rational_cube :
    dSix = 30 ↔ ∃ (v : Fin 33 → ℚ) (r : ℚ), 0 < r ∧
      ∀ w : Fin 33 → ℝ, (∀ i, |(v i : ℝ) - w i| ≤ (r : ℝ)) → w ∈ sevenTargets := by
  rw [dSix_eq_thirty_iff_rational_hole]
  constructor
  · rintro ⟨v,r,lead,hr,sep⟩
    let a := min r |v (Fin.last 32)| / 2
    have hm : 0 < min r |v (Fin.last 32)| := lt_min hr (abs_pos.mpr lead)
    have ha : 0 < a := half_pos hm
    have ar : a < r := (half_lt_self hm).trans_le (min_le_left ..)
    have al : a < |v (Fin.last 32)| := (half_lt_self hm).trans_le (min_le_right ..)
    refine ⟨v,a,ha,?_⟩
    intro w near
    apply (seven_iff w).mpr
    constructor
    · intro h
      have h' := near (Fin.last 32)
      rw [h, sub_zero] at h'
      exact (not_le_of_gt al) (by exact_mod_cast h')
    · intro h
      obtain ⟨i,far⟩ := sep w h
      exact (not_le_of_gt ar) (by exact_mod_cast far.trans (near i))
  · rintro ⟨v,r,hr,cost⟩
    have pos : 0 < (r : ℝ) := by exact_mod_cast hr
    have hc := (seven_iff _).mp (cost (fun i => (v i : ℝ)) (fun i => by simp [pos.le]))
    refine ⟨v,r,by exact_mod_cast hc.1,hr,?_⟩
    intro w hw
    by_contra! near
    exact ((seven_iff w).mp (cost w (fun i => (near i).le))).2 hw

theorem gap_six_eq_two_iff_closed_rational_cube :
    AlgebraicBoundary.gap 6 = 2 ↔ ∃ (v : Fin 33 → ℚ) (r : ℚ), 0 < r ∧
      ∀ w : Fin 33 → ℝ, (∀ i, |(v i : ℝ) - w i| ≤ (r : ℝ)) → w ∈ sevenTargets := by
  rw [← dSix_eq_30_iff_closed_rational_cube, AlgebraicBoundary.gap, AlgebraicBoundary.D_six,
    AlgebraicBoundary.d_six]
  rcases dSix_eq_thirty_or_thirty_two with h | h <;> omega

end Degree32Cost
end MultiplicationBudget
