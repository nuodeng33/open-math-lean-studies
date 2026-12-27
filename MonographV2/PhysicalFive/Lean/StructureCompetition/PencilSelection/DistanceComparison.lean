module

public import StructureCompetition.PencilSelection.TrialEstimate

/-!
# The two-output distance controls degree forty-four error

PAIR-OBSTRUCTION.md (8). The comparison factor is chosen from
the two input coefficient vectors, before choosing the old readout.
The local bounds also give one upper bound on each compact guarded
set, even if the selected programs have unbounded operands.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

variable {x : TrialSpace} {c : ℝ} {z : ℝ[X]}

theorem ComparisonCost.joint (h : ComparisonCost x c) (v : Ambient) :
    Metric.infDist (applyResponse (response x) v) ordinaryImage ≤
      (65*c)*(1+‖v‖)*Metric.infDist x jointImage := by
  have hc : 0 < c := zero_lt_one.trans_le h.1
  rw [mul_comm ((65*c)*(1+‖v‖)),← div_le_iff₀ (by positivity),Metric.le_infDist joint_nonempty]
  intro y hy
  rw [div_le_iff₀ (by positivity)]
  apply (h.trial hy v).trans
  calc
    _ ≤ (65+65*‖v‖)*(c*dist x y) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by ring

theorem RawPencil.comparison (Q : RawPencil) (hz : z ∈ Q.old) :
    Metric.infDist (coefficients (Q.f*Q.g+z)) ordinaryImage ≤
      comparisonFactor (packed Q.f Q.g)*(1+‖coefficients z‖)*rho24 Q.f Q.g := by
  rw [← Q.response_value hz]
  exact Q.guarded.cost.joint _

theorem RawPencil.all_seven (Q : RawPencil) (hz : z ∈ Q.old) :
    Metric.infDist (coefficients (Q.f*Q.g+z)) (closure allSevenImage) ≤
      comparisonFactor (packed Q.f Q.g)*(1+‖coefficients z‖)*rho24 Q.f Q.g := by
  rw [Metric.infDist_closure]
  exact (Metric.infDist_le_infDist_of_subset ordinary_actual ordinary_nonempty).trans
    (Q.comparison hz)

theorem RawPencil.zero_transfer (Q : RawPencil) (hz : z ∈ Q.old) (h : rho24 Q.f Q.g = 0) :
    coefficients (Q.f*Q.g+z) ∈ closure ordinaryImage := by
  have he := Q.comparison hz
  rw [h,mul_zero] at he
  exact (Metric.mem_closure_iff_infDist_zero ordinary_nonempty).mpr
    (le_antisymm he Metric.infDist_nonneg)

theorem comparison_compact {S : Set TrialSpace} (hs : IsCompact S)
    (hg : ∀ x ∈ S, GuardedTrial x) :
    ∃ C : ℝ, ∀ x ∈ S, 0 < comparisonFactor x ∧ comparisonFactor x ≤ C := by
  classical
  have h (x : TrialSpace) : ∃ c : ℝ, x ∈ S → ∀ᶠ y in 𝓝 x, comparisonFactor y ≤ c := by
    by_cases hx : x ∈ S
    · obtain ⟨c,hc⟩ := (hg x hx).local_bound
      exact ⟨c,fun _ => hc⟩
    exact ⟨0,fun hm => (hx hm).elim⟩
  choose c hc using h
  let U := fun x => {y | comparisonFactor y ≤ c x}
  obtain ⟨t,_,ht⟩ := hs.elim_nhds_subcover U hc
  obtain ⟨C,hC⟩ := (t.finite_toSet.image c).bddAbove
  refine ⟨C,fun x hx => ⟨(hg x hx).price_pos,?_⟩⟩
  obtain ⟨y,hxy⟩ := Set.mem_iUnion.mp (ht hx)
  obtain ⟨hy,h₁⟩ := Set.mem_iUnion.mp hxy
  exact le_trans h₁ (hC (Set.mem_image_of_mem c hy))

end
end StructureCompetition.PencilSelection
