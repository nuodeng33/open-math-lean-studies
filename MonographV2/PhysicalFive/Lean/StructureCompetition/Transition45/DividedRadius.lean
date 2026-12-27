module

public import StructureCompetition.Transition45.Telescope

/-! The divided series converges on a real neighborhood in the full product space. -/

@[expose] public section

namespace StructureCompetition.Transition45
open Filter Topology Set
noncomputable section

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {n : ℕ}
    {p : P} {z : P × ℝ} {f : P × ℝ → ℝ}
    {A : FormalMultilinearSeries ℝ (P × ℝ) ℝ}

theorem switch_norm (i : Fin (n+1)) (j : Fin n) :
    ‖switchAt (P := P) i j‖ ≤ 1 := by
  refine (switchAt (P := P) i j).opNorm_le_bound zero_le_one ?_
  intro z
  rw [one_mul,switch_apply,spine]
  split
  · exact le_rfl
  rw [flatten_apply,Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _)]
  exact norm_fst_le z

theorem horizontal_norm (A : FormalMultilinearSeries ℝ (P × ℝ) ℝ) (i : Fin (n+1)) :
    ‖horizontal A i‖ ≤ ‖A (n+1)‖ := by
  unfold horizontal
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have help (J : Finset (Fin n)) : (∏ j ∈ J, ‖switchAt (P := P) i j‖) ≤ 1 := by
    induction J using Finset.induction_on with
    | empty => simp
    | @insert j J h ih =>
      rw [Finset.prod_insert h]
      exact (mul_le_of_le_one_right (norm_nonneg _) ih).trans (switch_norm _ _)
  have prod := help Finset.univ
  refine (mul_le_of_le_one_right (norm_nonneg _) prod).trans ?_
  exact (((A (n+1)).curryMid i).le_opNorm (0,1)).trans_eq
    (by simp [Prod.norm_def])

theorem divided_norm (A : FormalMultilinearSeries ℝ (P × ℝ) ℝ) (n : ℕ) :
    ‖divided A n‖ ≤ 2^n * ‖A (n+1)‖ := by
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum fun i _ => horizontal_norm A i).trans ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right
    (by exact_mod_cast (Nat.lt_two_pow_self (n := n) : n+1 ≤ 2^n)) (norm_nonneg _)

theorem divided_radius (h : 0 < A.radius) : 0 < (divided A).radius := by
  obtain ⟨C,r,hC,hr,bnd⟩ := A.le_mul_pow_of_radius_pos h
  let ρ : NNReal := ⟨(2*r)⁻¹,by positivity⟩
  have hρ : 0 < ρ := by change 0 < (2*r)⁻¹;positivity
  refine (ENNReal.coe_pos.mpr hρ).trans_le ((divided A).le_radius_of_bound (C*r) ?_)
  intro n
  apply (mul_le_mul_of_nonneg_right
    ((divided_norm A n).trans (mul_le_mul_of_nonneg_left (bnd (n+1)) (by positivity)))
    (by positivity : 0 ≤ (ρ:ℝ)^n)).trans_eq
  change 2^n*(C*r^(n+1))*((2*r)⁻¹)^n = C*r
  rw [pow_succ,inv_pow,mul_pow]
  field_simp

end
end StructureCompetition.Transition45
