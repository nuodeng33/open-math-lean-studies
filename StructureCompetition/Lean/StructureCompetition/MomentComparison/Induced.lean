module

public import StructureCompetition.MomentComparison.Nuclear

/-! Induced nuclear operator cost and its pullback to the original Euclidean space. -/
@[expose] public section
namespace StructureCompetition.MomentComparison
open Filter Topology Metric Module
open scoped RealInnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

variable (Φ : Sym E →ₗ[ℝ] Sym F)

def mass := sSup (nuclear '' (Φ '' {Z | nuclear Z ≤ 1}))

lemma mass_bound : BddAbove (nuclear '' (Φ '' {Z | nuclear Z ≤ 1})) := by
  have hc : IsCompact {Z : Sym E | nuclear Z ≤ 1} := by
    apply (isCompact_closedBall (0 : Sym E) 1).of_isClosed_subset
      (isClosed_le nuclear_continuous continuous_const)
    intro z hz
    rw [mem_closedBall,dist_zero_right]
    exact (norm_le_nuclear _).trans hz
  exact ((hc.image Φ.continuous_of_finiteDimensional).image nuclear_continuous).bddAbove

lemma mass_le_on {A : Sym E} (ha : nuclear A ≤ 1) : nuclear (Φ A) ≤ mass Φ :=
  le_csSup (mass_bound Φ) ⟨_,⟨A,ha,rfl⟩,rfl⟩

lemma mass_nonneg : 0 ≤ mass Φ :=
  (nuclear_nonneg _).trans (mass_le_on Φ ((nuclear_eq_zero.mpr (rfl : (0 : Sym E) = 0)).le.trans zero_le_one))

theorem nuclear_map (A : Sym E) : nuclear (Φ A) ≤ mass Φ * nuclear A := by
  by_cases ha : A = 0
  · simp [ha,nuclear_eq_zero.mpr (rfl : (0 : Sym E) = 0),
      nuclear_eq_zero.mpr (rfl : (0 : Sym F) = 0)]
  have hp : 0 < nuclear A := (nuclear_nonneg _).lt_of_ne (Ne.symm (mt nuclear_eq_zero.mp ha))
  have hu : nuclear ((nuclear A)⁻¹ • A) ≤ 1 := by
    rw [nuclear_scale,abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ hp.ne']
  have h := mass_le_on Φ hu
  rw [map_smul,nuclear_scale,abs_of_pos (inv_pos.mpr hp),inv_mul_le_iff₀ hp,mul_comm] at h
  exact h

theorem mass_minimal :
    IsLeast {c : ℝ | 0 ≤ c ∧ ∀ Z, nuclear (Φ Z) ≤ c * nuclear Z} (mass Φ) := by
  refine ⟨⟨mass_nonneg Φ,nuclear_map Φ⟩,?_⟩
  rintro c ⟨hc,h⟩
  apply csSup_le
  · exact ⟨_,_,⟨(0 : Sym E),(nuclear_eq_zero.mpr rfl).le.trans zero_le_one,rfl⟩,rfl⟩
  rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
  exact (h x).trans (mul_le_of_le_one_right hc hx)

theorem pull_norm {Q : Op F} (h : ‖Q‖ ≤ 1) :
    ‖(pull Φ Q : Op E)‖ ≤ mass Φ := by
  apply op_le (Sym.self _) (mass_nonneg Φ)
  intro x
  rw [quad_pull,← nuclear_atom x]
  exact (observe_unit h _).trans (nuclear_map _ _)

end

end StructureCompetition.MomentComparison
